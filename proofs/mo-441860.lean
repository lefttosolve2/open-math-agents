import OMAStatements.S_mo_441860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p _ hp ξ
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  set ψ : AddChar (ZMod p) ℂ := (ZMod.stdAddChar).mulShift (-ξ)
  have hr : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ1 : χ ≠ 1 := by
    intro h
    apply quadraticChar_ne_one hr
    ext a
    have := congrArg (fun c : MulChar (ZMod p) ℂ => c a) h
    simp only [χ, MulChar.ringHomComp_apply, MulChar.one_apply_coe, eq_intCast, Int.cast_eq_one] at this
    rw [MulChar.one_apply_coe]
    exact this
  have hχq : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hsum : ∑ x : ZMod p, OMA.S_mo_441860.fLeg p x * ZMod.stdAddChar (-(ξ * x))
      = 1 + gaussSum χ ψ := by
    have hpt : ∀ x : ZMod p, OMA.S_mo_441860.fLeg p x * ZMod.stdAddChar (-(ξ * x))
        = (if x = 0 then 1 else 0) + χ x * ψ x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [OMA.S_mo_441860.fLeg]; exact χ.map_zero
      · simp [OMA.S_mo_441860.fLeg, hx, χ, ψ, AddChar.mulShift_apply]
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [gaussSum]
  have hg : ‖gaussSum χ ψ‖ ≤ Real.sqrt p := by
    by_cases hξ : ξ = 0
    · simp [ψ, hξ, gaussSum_one_right hχ1]
    · have hprim : ψ.IsPrimitive :=
        by
          intro a ha
          rw [AddChar.mulShift_mulShift]
          exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero (neg_ne_zero.2 hξ) ha)
      have h2 := congrArg (fun z => ‖z‖) (gaussSum_sq hχ1 hχq hprim)
      simp only [norm_pow, norm_mul, ZMod.card] at h2
      have h3 : ‖χ (-1)‖ = 1 := by
        simp only [χ, MulChar.ringHomComp_apply, eq_intCast]
        rcases quadraticChar_dichotomy (F := ZMod p) (a := -1) (neg_ne_zero.2 one_ne_zero) with h | h <;>
          simp [h]
      rw [h3, one_mul, Complex.norm_natCast] at h2
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [hsum]
  calc _ ≤ ‖(1:ℂ)‖ + ‖gaussSum χ ψ‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith
