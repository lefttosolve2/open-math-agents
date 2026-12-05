import OMAStatements.S_mo_38422
import Mathlib

/-!
The values of the signal on the lattice n / T are the Fourier coefficients of f (up to the sign of n),
so the hypothesis says that f and g have the same Fourier coefficients. The Fourier basis is a Hilbert
basis of L², so f = g, and then the two signals coincide everywhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T hT a f g H
  have key : ∀ (F : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ),
      fourierCoeff (⇑F) (-n) = OMA.S_mo_38422.signal a F (n / T) := by
    intro F n
    rw [fourierCoeff_eq_intervalIntegral _ (-n) a, neg_neg]
    unfold OMA.S_mo_38422.signal
    rw [Complex.real_smul]
    congr 1
    · rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
  have hfg : f = g := by
    apply (fourierBasis (T := T)).repr.injective
    ext m
    rw [fourierBasis_repr, fourierBasis_repr]
    have h1 := key f (-m)
    have h2 := key g (-m)
    rw [neg_neg] at h1 h2
    rw [h1, h2]
    exact H (-m)
  subst hfg
  intro x
  rfl
