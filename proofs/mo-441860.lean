import OMAStatements.S_mo_441860
import Mathlib.NumberTheory.GaussSum

open AddChar OMA.S_mo_441860

theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p _ hp ξ
  classical
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let ψ := (ZMod.stdAddChar (N := p)).mulShift (-ξ)
  have hχ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).2
      (quadraticChar_ne_one (by simpa [ZMod.ringChar_zmod_n] using hp))
  have hnorm : ‖gaussSum χ ψ‖ ≤ Real.sqrt p := by
    by_cases hξ : ξ = 0
    · have hψ : ψ = 1 := by simp [ψ, hξ]
      rw [hψ, gaussSum_one_right hχ, norm_zero]
      exact Real.sqrt_nonneg _
    · have hψ : ψ.IsPrimitive := by
        intro a ha
        dsimp only [ψ]
        rw [AddChar.mulShift_mulShift]
        exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (neg_ne_zero.mpr hξ) ha)
      have he := congrArg norm (gaussSum_mul_gaussSum_eq_card hχ hψ)
      rw [← star_gaussSum_eq] at he
      have hs : ‖gaussSum χ ψ‖ ^ 2 = (p : ℝ) := by
        simpa [norm_mul, pow_two, ZMod.card, Complex.norm_natCast] using he
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ)),
        norm_nonneg (gaussSum χ ψ), Real.sqrt_nonneg (p : ℝ)]
  have hsum : (∑ x : ZMod p, fLeg p x * ZMod.stdAddChar (-(ξ * x))) =
      gaussSum χ ψ + 1 := by
    have hδ : (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) = 1 := by simp
    rw [gaussSum, ← hδ, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = 0
    · subst x
      simp [fLeg, χ, ψ]
    · simp [fLeg, χ, ψ, hx, neg_mul]
  rw [hsum]
  exact (norm_add_le _ _).trans (by simpa using add_le_add_right hnorm (1 : ℝ))
