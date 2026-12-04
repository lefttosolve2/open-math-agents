import OMAStatements.S_arxiv_2610_12280
import Mathlib

open OMA.S_arxiv_2610_12280

lemma OMA.ld_mul {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x y : Rˣ) :
    logDerivative δ (x * y) = logDerivative δ x + logDerivative δ y := by
  unfold logDerivative
  simp only [Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  have hx := x.mul_inv
  have hy := y.mul_inv
  linear_combination (δ ↑y * ↑y⁻¹) * hx + (δ ↑x * ↑x⁻¹) * hy

lemma OMA.ld_inv {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x : Rˣ) :
    logDerivative δ x⁻¹ = - logDerivative δ x := by
  have h := OMA.ld_mul δ x x⁻¹
  have h1 : logDerivative δ (1 : Rˣ) = 0 := by
    simp [logDerivative]
  rw [mul_inv_cancel, h1] at h
  linear_combination -h

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ δL hs hτ _ hι
  refine ⟨?_, ?_⟩
  · rintro α ⟨h, rfl⟩
    refine ⟨logDerivative δ h, ?_⟩
    rw [div_eq_mul_inv, OMA.ld_mul, OMA.ld_inv]
    simp [logDerivative, hs]
    ring
  · intro α x hx
    have h1 := congrArg (logDerivative δL) hx
    rw [OMA.ld_mul] at h1
    have e1 : logDerivative δL (Units.map τ.toMonoidHom x) = τ (logDerivative δL x) := by
      simp [logDerivative, hτ]
    have e2 : logDerivative δL (Units.map ι.toMonoidHom α) = ι (logDerivative δ α) := by
      simp [logDerivative, hι]
    rw [e1, e2] at h1
    linear_combination h1
