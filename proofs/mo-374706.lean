import OMAStatements.S_mo_374706
import Mathlib

-- Credit: @Oceanswave

/-!
# Solution to MathOverflow 374706

Every continuous ring homomorphism `f : ℂ →+* ℂ` is either the identity or complex conjugation:
1. `f` fixes `ℚ` (as a ring homomorphism), hence fixes `ℝ` by continuity and density of `ℚ ⊆ ℝ`.
2. Since `f(I)^2 = f(-1) = -1 = I^2`, we have `f(I) = I` or `f(I) = -I`.
3. Writing each `z : ℂ` as `(z.re : ℂ) + (z.im : ℂ) * I` shows `f = RingHom.id ℂ` in the first
   case and `f = starRingEnd ℂ` in the second.
-/

namespace OMA.S_mo_374706

private theorem main_proved :
    ∀ f : ℂ →+* ℂ, Continuous f → f = RingHom.id ℂ ∨ f = starRingEnd ℂ := by
  intro f hf
  have hreal : ∀ x : ℝ, f (x : ℂ) = (x : ℂ) := by
    have heq : (fun x : ℝ => f (x : ℂ)) = (fun x : ℝ => (x : ℂ)) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).equalizer
        (hf.comp Complex.continuous_ofReal) Complex.continuous_ofReal <| by
        funext q
        change f ((q : ℝ) : ℂ) = ((q : ℝ) : ℂ)
        rw [Complex.ofReal_ratCast, map_ratCast]
    exact congr_fun heq
  have hI_sq : (f Complex.I - Complex.I) * (f Complex.I + Complex.I) = 0 := by
    have h1 : f Complex.I ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linear_combination h1 - Complex.I_sq
  rcases mul_eq_zero.mp hI_sq with hpos | hneg
  · left
    have hI : f Complex.I = Complex.I := sub_eq_zero.mp hpos
    ext z
    rw [RingHom.id_apply]
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hreal z.re, hreal z.im, hI, Complex.re_add_im]
  · right
    have hI : f Complex.I = -Complex.I := by linear_combination hneg
    ext z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, hreal z.re, hreal z.im, hI]
    conv_rhs => rw [← Complex.re_add_im z]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]

end OMA.S_mo_374706

/-- Direct proof of MathOverflow 374706 via density of `ℚ` in `ℝ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_374706.main :=
  OMA.S_mo_374706.main_proved
