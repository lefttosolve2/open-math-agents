import OMAStatements.S_mo_321713
import Mathlib

open OMA.S_mo_321713 TensorProduct

namespace OMA.P_mo_321713

/-- The group algebra of the group of order two. -/
abbrev G := Multiplicative (ZMod 2)
abbrev H := MonoidAlgebra ℂ G

/-- The coefficient of `h`. -/
noncomputable def φ (h : G) : H →ₗ[ℂ] ℂ :=
  (Finsupp.lapply h).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem φ_single (h g : G) (a : ℂ) : φ h (MonoidAlgebra.single g a) = if g = h then a else 0 := by
  simp [φ, MonoidAlgebra.coeffLinearEquiv, Finsupp.single_apply]

/-- The coefficient of `h ⊗ h`. -/
noncomputable def Φ (h : G) : H ⊗[ℂ] H →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (φ h) (φ h))

theorem Φ_tmul (h : G) (a b : H) : Φ h (a ⊗ₜ b) = φ h a * φ h b := by
  simp [Φ]

theorem comul_single (g : G) :
    Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g (1 : ℂ) ⊗ₜ MonoidAlgebra.single g (1 : ℂ) := by
  rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply]

theorem Φ_comul (h : G) (x : H) : Φ h (Coalgebra.comul x) = φ h x := by
  have : Φ h ∘ₗ Coalgebra.comul = φ h := by
    apply MonoidAlgebra.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
    rw [comul_single, Φ_tmul, φ_single]
    split_ifs <;> simp
  exact congrArg (fun f => f x) this

theorem not_surj : ¬ Function.Surjective (algebraMap ℂ H) := by
  intro hs
  obtain ⟨c, hc⟩ := hs (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  have h1 := congrArg (φ (Multiplicative.ofAdd 1)) hc
  have h0 := congrArg (φ 1) hc
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply] at h1 h0
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h0
  rw [φ_single, φ_single] at h1 h0
  simp at h1 h0
  exact absurd h1 (by rw [h0]; norm_num)

theorem coderivation_zero (d : H →ₗ[ℂ] H) (hd : IsCoderivation d) : d = 0 := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, LinearMap.zero_comp,
    LinearMap.zero_apply]
  set x := d (MonoidAlgebra.single g 1) with hx
  have e := congrArg (fun f => f (MonoidAlgebra.single g (1 : ℂ))) hd
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at e
  rw [comul_single, TensorProduct.map_tmul, TensorProduct.map_tmul] at e
  simp only [LinearMap.id_apply] at e
  have hcoef : ∀ h, φ h x = 0 := by
    intro h
    have e2 := congrArg (Φ h) e
    rw [Φ_comul, map_add, Φ_tmul, Φ_tmul, φ_single] at e2
    by_cases hg : g = h
    · subst hg
      simp at e2
      linear_combination e2
    · simpa [hg] using e2
  rw [← MonoidAlgebra.coeff_inj]
  ext h
  have := hcoef h
  simpa [φ, MonoidAlgebra.coeffLinearEquiv] using this

end OMA.P_mo_321713

open OMA.P_mo_321713 in
theorem OMA.solution : type_of% @OMA.S_mo_321713.main :=
  ⟨H, inferInstance, inferInstance, not_surj, coderivation_zero⟩
