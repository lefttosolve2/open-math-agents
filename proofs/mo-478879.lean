import OMAStatements.S_mo_478879
import Mathlib

/-!
# Proof for mo-478879: A regular bimodule projective on each side but not as a bimodule

For `A = Polynomial ℚ`, `A` is free (hence projective) over `A`, whereas `A` is
not projective over `A ⊗[ℚ] A` under multiplication `μ = lmul' ℚ`. A linear
splitting `s : A →ₗ[A ⊗[ℚ] A] A ⊗[ℚ] A` would yield `e = s 1` satisfying
`μ e = 1` and `(X ⊗ₜ 1 - 1 ⊗ₜ X) * e = 0`. Mapping `A ⊗[ℚ] A` into the
integral domain `Polynomial A` by `p ⊗ₜ q ↦ p.map C * q` preserves `μ` after
evaluating at `X` (so `φ e ≠ 0`) while sending `X ⊗ₜ 1 - 1 ⊗ₜ X` to `C X - X ≠ 0`,
giving a zero-divisor contradiction.
-/

open scoped TensorProduct

/-- Proof of `OMA.S_mo_478879.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  dsimp only
  let A := Polynomial ℚ
  let : Algebra (A ⊗[ℚ] A) A :=
    (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  refine ⟨inferInstance, ?_⟩
  intro hproj
  let μ : (A ⊗[ℚ] A) →ₗ[A ⊗[ℚ] A] A := Algebra.linearMap (A ⊗[ℚ] A) A
  have hsurj : Function.Surjective μ := by
    intro p
    refine ⟨p ⊗ₜ[ℚ] 1, ?_⟩
    change Algebra.TensorProduct.lmul' (S := A) ℚ (p ⊗ₜ[ℚ] 1) = p
    simp
  obtain ⟨s, hs⟩ := Module.projective_lifting_property μ LinearMap.id hsurj
  set e : A ⊗[ℚ] A := s 1
  have he_mul : Algebra.TensorProduct.lmul' (S := A) ℚ e = 1 := by
    have h1 : μ (s 1) = (μ.comp s) 1 := rfl
    rw [hs] at h1
    exact h1
  let xL : A ⊗[ℚ] A := Polynomial.X ⊗ₜ[ℚ] 1
  let xR : A ⊗[ℚ] A := 1 ⊗ₜ[ℚ] Polynomial.X
  have hxL_smul : xL • (1 : A) = Polynomial.X := by
    change Algebra.TensorProduct.lmul' (S := A) ℚ xL * 1 = Polynomial.X
    simp [xL]
  have hxR_smul : xR • (1 : A) = Polynomial.X := by
    change Algebra.TensorProduct.lmul' (S := A) ℚ xR * 1 = Polynomial.X
    simp [xR]
  have he_comm : (xL - xR) * e = 0 := by
    have hL : xL * e = s Polynomial.X := by
      calc
        xL * e = xL • s 1 := rfl
        _ = s (xL • (1 : A)) := (s.map_smul xL 1).symm
        _ = s Polynomial.X := by rw [hxL_smul]
    have hR : xR * e = s Polynomial.X := by
      calc
        xR * e = xR • s 1 := rfl
        _ = s (xR • (1 : A)) := (s.map_smul xR 1).symm
        _ = s Polynomial.X := by rw [hxR_smul]
    rw [sub_mul, hL, hR, sub_self]
  let fL : A →ₐ[ℚ] Polynomial A := Polynomial.aeval (Polynomial.C (Polynomial.X : A))
  let fR : A →ₐ[ℚ] Polynomial A := Polynomial.aeval (Polynomial.X : Polynomial A)
  let φ : (A ⊗[ℚ] A) →ₐ[ℚ] Polynomial A := Algebra.TensorProduct.productMap fL fR
  let evAlg : Polynomial A →ₐ[ℚ] A := (Polynomial.aeval (Polynomial.X : A)).restrictScalars ℚ
  have hevL : ∀ p : A, evAlg (fL p) = p := by
    have hhom : evAlg.comp fL = AlgHom.id ℚ A := by
      apply Polynomial.algHom_ext
      simp [evAlg, fL, Polynomial.aeval_X]
      rfl
    intro p
    exact AlgHom.congr_fun hhom p
  have hevR : ∀ q : A, evAlg (fR q) = q := by
    have hhom : evAlg.comp fR = AlgHom.id ℚ A := by
      apply Polynomial.algHom_ext
      simp [evAlg, fR, Polynomial.aeval_X]
      rfl
    intro q
    exact AlgHom.congr_fun hhom q
  have hev_phi : ∀ z : A ⊗[ℚ] A, evAlg (φ z) = Algebra.TensorProduct.lmul' (S := A) ℚ z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [φ, Algebra.TensorProduct.productMap_apply_tmul, map_mul, hevL, hevR,
        Algebra.TensorProduct.lmul'_apply_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hzero : φ (xL - xR) * φ e = 0 := by
    rw [← map_mul, he_comm, map_zero]
  have hne1 : φ e ≠ 0 := by
    intro h0
    have h1 := congrArg evAlg h0
    rw [hev_phi, he_mul, map_zero] at h1
    exact one_ne_zero h1
  have hne2 : φ (xL - xR) ≠ 0 := by
    intro h0
    have hdiff : φ (xL - xR) = Polynomial.C (Polynomial.X : A) - Polynomial.X := by
      simp only [map_sub, φ, xL, xR, Algebra.TensorProduct.productMap_apply_tmul,
        map_one, mul_one, one_mul, fL, fR]
      rw [Polynomial.aeval_X, Polynomial.aeval_X]
    rw [hdiff] at h0
    have hc := congrArg (fun P : Polynomial A => P.coeff 1) h0
    simp at hc
  rcases mul_eq_zero.mp hzero with h | h
  · exact hne2 h
  · exact hne1 h
