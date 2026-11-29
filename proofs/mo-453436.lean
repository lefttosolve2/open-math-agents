import OMAStatements.S_mo_453436

/-!
Counterexample from the comments on the MathOverflow thread: `F = ℚ[ℤ/4]`, `G = ℚ[ℤ/2]`,
`φ` induced by the reduction `ℤ/4 → ℤ/2`, and `H = ℚ · 1`. The element `[1] - [3]` lies in
`φ⁻¹(H)`, but its coproduct `[1] ⊗ [1] - [3] ⊗ [3]` is not in `φ⁻¹(H) ⊗ φ⁻¹(H)`: the functional
`x ↦ (φ x)_1` vanishes on `φ⁻¹(H)`, while `(λ ⊗ id)(Δ([1] - [3])) = [1] - [3] ≠ 0`.
-/

namespace OMA.P_mo_453436

open OMA.S_mo_453436

open TensorProduct

abbrev F := AddMonoidAlgebra ℚ (ZMod 4)
abbrev G := AddMonoidAlgebra ℚ (ZMod 2)

def f : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

noncomputable def φ : F →ₐc[ℚ] G := AddMonoidAlgebra.mapDomainBialgHom ℚ f

theorem hφ (x : F) : φ x = AddMonoidAlgebra.mapDomain f x := rfl

noncomputable def lam : F →ₗ[ℚ] ℚ where
  toFun x := (φ x).coeff 1
  map_add' x y := by simp
  map_smul' c x := by simp


theorem lam_single (a : ZMod 4) (c : ℚ) :
    lam (AddMonoidAlgebra.single a c) = if f a = 1 then c else 0 := by
  simp only [lam, LinearMap.coe_mk, AddHom.coe_mk, hφ, AddMonoidAlgebra.mapDomain_single]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem lam_bot (x : F) (hx : x ∈ (⊥ : Subalgebra ℚ G).comap (φ : F →ₐ[ℚ] G)) : lam x = 0 := by
  rw [Subalgebra.mem_comap, Algebra.mem_bot] at hx
  obtain ⟨c, hc⟩ := hx
  show (φ x).coeff 1 = 0
  have : (φ : F →ₐ[ℚ] G) x = φ x := rfl
  rw [← this, ← hc, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
    Finsupp.single_apply]
  simp

theorem key : ¬ ∀ (k F G : Type) [Field k] [Ring F] [Ring G] [HopfAlgebra k F]
    [HopfAlgebra k G] (φ : F →ₐc[k] G) (H : Subalgebra k G),
    IsHopfSubalgebra H → IsHopfSubalgebra (H.comap (φ : F →ₐ[k] G)) := by
  intro h
  have hbot : IsHopfSubalgebra (⊥ : Subalgebra ℚ G) := by
    constructor
    · intro x hx
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
      refine ⟨c • ((1 : (⊥ : Subalgebra ℚ G)) ⊗ₜ (1 : (⊥ : Subalgebra ℚ G))), ?_⟩
      rw [map_smul, TensorProduct.map_tmul]
      simp [Algebra.algebraMap_eq_smul_one]
      rfl
    · intro x hx
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
      exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) c
  set x : F := AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 3 1 with hxdef
  have hx : x ∈ (⊥ : Subalgebra ℚ G).comap (φ : F →ₐ[ℚ] G) := by
    rw [Subalgebra.mem_comap]
    have : (φ : F →ₐ[ℚ] G) x = 0 := by
      show φ x = 0
      rw [hxdef, map_sub, hφ, hφ, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
      rw [show f 3 = f 1 from by decide, sub_self]
    rw [this]; exact Subalgebra.zero_mem _
  let L : F ⊗[ℚ] F →ₗ[ℚ] F := (TensorProduct.lid ℚ F).toLinearMap ∘ₗ TensorProduct.map lam LinearMap.id
  have hL0 : ∀ t, L (TensorProduct.map ((⊥ : Subalgebra ℚ G).comap (φ : F →ₐ[ℚ] G)).val.toLinearMap
      ((⊥ : Subalgebra ℚ G).comap (φ : F →ₐ[ℚ] G)).val.toLinearMap t) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [L, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul]
      rw [show lam ((Subalgebra.comap (φ : F →ₐ[ℚ] G) ⊥).val.toLinearMap a) = 0 from lam_bot a a.2,
        zero_smul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  obtain ⟨t, ht⟩ := (h ℚ F G φ ⊥ hbot).1 x hx
  have hL0 := hL0 t
  rw [ht] at hL0
  have hc : L (CoalgebraStruct.comul (R := ℚ) x) = x := by
    rw [hxdef, map_sub, map_sub, AddMonoidAlgebra.comul_single, AddMonoidAlgebra.comul_single]
    have f1 : f 1 = 1 := by decide
    have f3 : f 3 = 1 := by decide
    simp [L, lam_single, f1, f3]
  rw [hc] at hL0
  have : x.coeff 1 = 0 := by rw [hL0]; rfl
  rw [hxdef, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.sub_apply, Finsupp.single_apply,
    Finsupp.single_apply] at this
  rw [if_pos rfl, if_neg (by decide)] at this
  norm_num at this

end OMA.P_mo_453436

theorem OMA.solution : type_of% @OMA.S_mo_453436.main := OMA.P_mo_453436.key
