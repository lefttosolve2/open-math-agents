import OMAStatements.S_mo_441860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p _ hp2 ξ
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχdef
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hχapp : ∀ x, χ x = ((quadraticChar (ZMod p) x : ℤ) : ℂ) := fun x => rfl
  have hf : ∀ x, OMA.S_mo_441860.fLeg p x = (if x = 0 then 1 else 0) + χ x := by
    intro x
    unfold OMA.S_mo_441860.fLeg
    by_cases hx : x = 0
    · simp [hx, hχapp]
    · simp [hx, hχapp]
  have hsplit : ∑ x : ZMod p, OMA.S_mo_441860.fLeg p x * ZMod.stdAddChar (-(ξ * x))
      = 1 + ∑ x : ZMod p, χ x * ZMod.stdAddChar (-(ξ * x)) := by
    simp_rw [hf, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp
  rw [hsplit]
  by_cases hξ : ξ = 0
  · have : ∑ x : ZMod p, χ x * ZMod.stdAddChar (-(ξ * x)) = 0 := by
      simp only [hξ, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, hχapp]
      rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
    rw [this, add_zero, norm_one]
    have := Real.sqrt_nonneg (p : ℝ)
    linarith
  · have hprim : (AddChar.mulShift (ZMod.stdAddChar (N := p)) (-ξ)).IsPrimitive := by
      intro a ha
      rw [AddChar.mulShift_mulShift]
      exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (neg_ne_zero.mpr hξ) ha)
    have hG : ∑ x : ZMod p, χ x * ZMod.stdAddChar (-(ξ * x))
        = gaussSum χ (AddChar.mulShift (ZMod.stdAddChar (N := p)) (-ξ)) := by
      simp [gaussSum, neg_mul]
    have hsq : gaussSum χ (AddChar.mulShift (ZMod.stdAddChar (N := p)) (-ξ)) ^ 2
        = χ (-1) * Fintype.card (ZMod p) :=
      gaussSum_sq ((MulChar.ringHomComp_ne_one_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr
        (quadraticChar_ne_one hF)) ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)) hprim
    have hm1 : ‖χ (-1)‖ = 1 := by
      rw [hχapp]
      rcases quadraticChar_dichotomy (F := ZMod p) (a := -1) (by simp) with h | h <;> simp [h]
    set G := gaussSum χ (AddChar.mulShift (ZMod.stdAddChar (N := p)) (-ξ))
    have hnorm : ‖G‖ = Real.sqrt p := by
      have h2 : ‖G‖ ^ 2 = (p : ℝ) := by
        rw [← norm_pow, hsq, norm_mul, hm1, one_mul, ZMod.card]
        simp
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
    rw [hG]
    calc ‖1 + G‖ ≤ ‖(1 : ℂ)‖ + ‖G‖ := norm_add_le _ _
      _ = Real.sqrt p + 1 := by rw [norm_one, hnorm]; ring
