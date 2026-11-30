import Mathlib

/-!
# Dense adjoint domain for an integer-map operator

Does every integer map generate a von Neumann algebra of type I?,
the question about the finite-fiber criterion in the opening paragraph.
https://mathoverflow.net/questions/289548

The linear operator on finitely supported sequences sends the i-th standard
basis vector of complex ℓ² to the m(i)-th standard basis vector. Its Hilbert
space adjoint is densely defined exactly when each fiber of m is finite.
-/

namespace OMA.S_mo_289548

noncomputable section

abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable def finiteEmbed : (ℕ →₀ ℂ) →ₗ[ℂ] H where
  toFun f := by
    have hf : Memℓp (fun i : ℕ => f i) 0 := memℓp_zero_iff.mpr f.hasFiniteSupport
    exact ⟨fun i => f i, hf.of_exponent_ge (by norm_num)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def finiteEquiv : (ℕ →₀ ℂ) ≃ₗ[ℂ] finiteEmbed.range :=
  LinearEquiv.ofInjective finiteEmbed (by
    intro f g h
    exact Finsupp.ext fun i => congrArg (fun v : H => v i) h)

noncomputable def basisVector (i : ℕ) : H := lp.single 2 i 1

noncomputable def integerMap (m : ℕ → ℕ) : H →ₗ.[ℂ] H where
  domain := finiteEmbed.range
  toFun := (Finsupp.linearCombination ℂ (basisVector ∘ m)).comp
    finiteEquiv.symm.toLinearMap

theorem main : ∀ m : ℕ → ℕ,
    Dense ((integerMap m).adjoint.domain : Set H) ↔ ∀ j, (m ⁻¹' {j}).Finite := by
  sorry

end

end OMA.S_mo_289548
