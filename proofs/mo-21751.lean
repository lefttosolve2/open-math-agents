import OMAStatements.S_mo_21751

-- Problem: points of an étale equivalence relation (MathOverflow 21751)
-- Upstream: formal-conjectures statements/mo-21751.lean (declaration OMA.S_mo_21751.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- The kernels of a ⊗ b ↦ a * b and a ⊗ b ↦ a * conj b are two different primes of ℂ ⊗[ℝ] ℂ
-- (I ⊗ I + 1 ⊗ 1 lies in the first kernel only), while PrimeSpectrum ℂ is a single point.

namespace OMA.P21751

open TensorProduct

noncomputable def φ1 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ

noncomputable def φ2 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom

noncomputable def x : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] Complex.I + 1 ⊗ₜ[ℝ] 1

theorem hx1 : φ1 x = 0 := by
  simp [φ1, x, Algebra.TensorProduct.lmul'_apply_tmul]

theorem hx2 : φ2 x ≠ 0 := by
  simp only [φ2, x, map_add, Algebra.TensorProduct.productMap_apply_tmul]
  simp

end OMA.P21751

open OMA.P21751 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let p1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ1.toRingHom, RingHom.ker_isPrime _⟩
  let p2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ2.toRingHom, RingHom.ker_isPrime _⟩
  have h : p1 = p2 := hinj (Subsingleton.elim _ _)
  have h' : x ∈ p1.asIdeal := by
    show φ1.toRingHom x = 0
    exact hx1
  rw [h] at h'
  exact hx2 h'
