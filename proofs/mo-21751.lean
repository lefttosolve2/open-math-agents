import OMAStatements.S_mo_21751
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.NormNum

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro h
  let μ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)
  let ν : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom (fun _ _ => Commute.all _ _)
  let o : PrimeSpectrum ℂ := ⟨⊥, inferInstance⟩
  let p := PrimeSpectrum.comap μ.toRingHom o
  let q := PrimeSpectrum.comap ν.toRingHom o
  have he : p = q := h (Subsingleton.elim _ _)
  let z : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
  have hp : z ∈ p.asIdeal := by
    change μ z ∈ (⊥ : Ideal ℂ)
    simp [μ, z, Algebra.TensorProduct.lift_tmul]
  have hq : z ∈ q.asIdeal := he ▸ hp
  change ν z ∈ (⊥ : Ideal ℂ) at hq
  simp [ν, z, Algebra.TensorProduct.lift_tmul, Complex.conjAe_coe] at hq
