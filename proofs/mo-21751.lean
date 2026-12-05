import OMAStatements.S_mo_21751
import Mathlib.Tactic.Linarith

/-!
# Proof that `|Spec (ℂ ⊗[ℝ] ℂ)| → |Spec ℂ| × |Spec ℂ|` is not injective

Because `ℂ` is a field, `PrimeSpectrum ℂ` has a single point `⊥`, so `PrimeSpectrum ℂ × PrimeSpectrum ℂ`
is a subsingleton. On the other hand, the `ℝ`-algebra homomorphisms `a ⊗ b ↦ a * b` and
`a ⊗ b ↦ a * star b` from `ℂ ⊗[ℝ] ℂ` to `ℂ` have distinct prime kernels separated by
`i ⊗ 1 - 1 ⊗ i`.
-/

namespace OMA.S_mo_21751_proof

open TensorProduct

private def conjAlgHom : ℂ →ₐ[ℝ] ℂ where
  toFun := star
  map_one' := star_one _
  map_mul' a b := by rw [star_mul, mul_comm]
  map_zero' := star_zero _
  map_add' := star_add
  commutes' r := by
    apply Complex.ext <;> simp

end OMA.S_mo_21751_proof

open TensorProduct OMA.S_mo_21751_proof in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let φ₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
  let φ₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) conjAlgHom
  let p₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₂.toRingHom, RingHom.ker_isPrime _⟩
  have hp_ne : p₁ ≠ p₂ := by
    intro hp
    let x : ℂ ⊗[ℝ] ℂ := (Complex.I ⊗ₜ[ℝ] 1) - (1 ⊗ₜ[ℝ] Complex.I)
    have hx1 : x ∈ p₁.asIdeal := by
      change φ₁ x = 0
      dsimp [φ₁, x]
      rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul]
      simp
    have hx2 : x ∈ p₂.asIdeal := by
      rw [← hp]
      exact hx1
    change φ₂ x = 0 at hx2
    dsimp [φ₂, x] at hx2
    rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul] at hx2
    have him := congrArg Complex.im hx2
    simp [conjAlgHom] at him
  have hbot : ∀ q : PrimeSpectrum ℂ, q.asIdeal = ⊥ :=
    fun q => (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
  have heq :
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₁,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₁) =
      (PrimeSpectrum.comap (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₂,
        PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℂ).toRingHom p₂) := by
    ext1
    · exact PrimeSpectrum.ext ((hbot _).trans (hbot _).symm)
    · exact PrimeSpectrum.ext ((hbot _).trans (hbot _).symm)
  exact hp_ne (hinj heq)
