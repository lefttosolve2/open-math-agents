import OMAStatements.S_mo_441860
import Mathlib.NumberTheory.GaussSum

-- Problem: the Legendre symbol (patched at 0) has Fourier transform ≤ √p + 1 (MathOverflow 441860)
-- Credit: @yhay81
-- f = χ + δ₀ with χ the quadratic character, so f̂(ξ) = 1 + gaussSum χ (ψ.mulShift (-ξ)). This
-- Gauss sum is 0 for ξ = 0 and has norm √p otherwise (gaussSum_sq, gaussSum_mulShift).

open OMA.S_mo_441860 in
theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p _ hp2 ξ
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχ
  set ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar with hψ
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hne : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).2 (quadraticChar_ne_one hchar)
  have hquad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hf : ∀ x, fLeg p x * ψ (-(ξ * x)) = χ x * (ψ.mulShift (-ξ)) x +
      (if x = 0 then ψ (-(ξ * x)) else 0) := by
    intro x
    rw [AddChar.mulShift_apply, neg_mul]
    by_cases hx : x = 0
    · subst hx; simp [fLeg, χ, quadraticChar_zero]
    · simp [fLeg, χ, hx]
  rw [Finset.sum_congr rfl (fun x _ => hf x), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, mul_zero, neg_zero, AddChar.map_zero_eq_one]
  have hG : ‖gaussSum χ (ψ.mulShift (-ξ))‖ ≤ Real.sqrt p := by
    by_cases hξ : ξ = 0
    · rw [hξ, neg_zero, AddChar.mulShift_zero, gaussSum_one_right hne, norm_zero]
      exact Real.sqrt_nonneg _
    · have hprim : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar p
      have hsq := gaussSum_sq hne hquad hprim
      have hnorm : ‖gaussSum χ ψ‖ = Real.sqrt p := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, hsq, norm_mul, ZMod.card]
        have h1 : ‖χ (-1)‖ = 1 := by
          rcases quadraticChar_dichotomy (F := ZMod p) (a := -1) (by simp) with h | h <;>
            simp [χ, h]
        rw [h1, one_mul]
        simp
      let a : (ZMod p)ˣ := Units.mk0 (-ξ) (neg_ne_zero.2 hξ)
      have hs := gaussSum_mulShift χ ψ a
      have ha : ‖χ (a : ZMod p)‖ = 1 := by
        rcases quadraticChar_dichotomy (F := ZMod p) (a := (a : ZMod p)) a.ne_zero with h | h <;>
          simp [χ, h]
      have := congrArg norm hs
      rw [norm_mul, ha, one_mul, hnorm] at this
      exact this.le
  calc ‖gaussSum χ (ψ.mulShift (-ξ)) + 1‖ ≤ ‖gaussSum χ (ψ.mulShift (-ξ))‖ + ‖(1 : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt p + 1 := by rw [norm_one]; linarith
