import OMAStatements.S_mo_21751
import Mathlib

-- Credit: @Oceanswave

/-!
Proof that the projection map `PrimeSpectrum (ℂ ⊗[ℝ] ℂ) → PrimeSpectrum ℂ × PrimeSpectrum ℂ`
is not injective (`mo-21751`).

Since `ℂ` is a field, its only prime ideal is `⊥`, so any two points of `PrimeSpectrum (ℂ ⊗[ℝ] ℂ)`
have the same image. The kernels of the multiplication map `z ⊗ w ↦ z * w` and the conjugate
multiplication map `z ⊗ w ↦ z * star w` are two distinct prime ideals, distinguished by
`I ⊗ 1 - 1 ⊗ I`.
-/

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let f₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ
  let f₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
      (fun _ _ => Commute.all _ _)
  let p₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f₁.toRingHom, RingHom.ker_isPrime f₁.toRingHom⟩
  let p₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f₂.toRingHom, RingHom.ker_isPrime f₂.toRingHom⟩
  have hspec : ∀ q₁ q₂ : PrimeSpectrum ℂ, q₁ = q₂ := fun q₁ q₂ => by
    apply PrimeSpectrum.ext
    rw [Ideal.eq_bot_of_prime q₁.asIdeal, Ideal.eq_bot_of_prime q₂.asIdeal]
  have hp : p₁ = p₂ := hinj (Prod.ext (hspec _ _) (hspec _ _))
  let x : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
  have hx₁ : x ∈ p₁.asIdeal := (RingHom.mem_ker (f := f₁.toRingHom)).mpr <| by
    change Algebra.TensorProduct.lmul' ℝ (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) = 0
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    ring
  have hx₂ : x ∈ p₂.asIdeal := hp ▸ hx₁
  have hf₂ : f₂ x = 0 := (RingHom.mem_ker (f := f₂.toRingHom)).mp hx₂
  have hval : f₂ x = 2 * Complex.I := by
    change Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
        (fun _ _ => Commute.all _ _) (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) =
      2 * Complex.I
    rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    change Complex.I * starRingEnd ℂ 1 - 1 * starRingEnd ℂ Complex.I = 2 * Complex.I
    rw [map_one, Complex.conj_I]
    ring
  rw [hval] at hf₂
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero hf₂
