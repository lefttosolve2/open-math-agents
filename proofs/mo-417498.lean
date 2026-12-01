import OMAStatements.S_mo_417498
import Mathlib

open OMA.S_mo_417498
open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_417498.main := by
  intro 𝕂 _ n A U V s hs hU hV hVV
  dsimp
  intro hA
  let D : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂 := diagonal (fun i => (s i : 𝕂))
  let R : Matrix Unit (Fin (n+1)) 𝕂 := firstRow U * D
  let Q : Matrix (Fin (n+1) ⊕ Unit) (Fin (n+1)) 𝕂 := fromRows (U * D) R
  have hrow : firstRow A = R * Vᴴ := by
    ext z j
    simp [firstRow, R, hA, D, Matrix.mul_apply]
  have hB : fromRows A (firstRow A) = Q * Vᴴ := by
    rw [show Q * Vᴴ = fromRows (U * D * Vᴴ) (R * Vᴴ) from Matrix.fromRows_mul _ _ _, hrow, hA]
  have hG : Dᴴ * D + Rᴴ * R = Qᴴ * Q := by
    unfold Q
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.conjTranspose_mul]
    simp [R, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U D, hU, Matrix.one_mul]
  have cancel (x : Fin (n+1) → 𝕂) : Vᴴ *ᵥ (V *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hinj : Function.Injective V.mulVec := fun x y h => by
    simpa only [cancel] using congrArg (fun t => Vᴴ *ᵥ t) h
  constructor
  · intro σ x
    rw [hB, hG]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
      cancel, ← Matrix.mulVec_smul, hinj.eq_iff]
  · intro σ x y
    rw [hB]
    change _ ↔ (Q *ᵥ x = (σ : 𝕂) • y ∧ Qᴴ *ᵥ y = (σ : 𝕂) • x)
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
      cancel, ← Matrix.mulVec_smul, hinj.eq_iff]
