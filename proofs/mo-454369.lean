import OMAStatements.S_mo_454369
import Mathlib

/-- Functional equation at tau = I, z = 1/2. -/
theorem OMA.aux_fe :
    jacobiTheta₂ (1 / 2) Complex.I
      = Complex.exp (-(Real.pi : ℂ) / 4) * jacobiTheta₂ (Complex.I / 2) Complex.I := by
  have h := jacobiTheta₂_functional_equation (1 / 2) Complex.I
  have h1 : (-Complex.I * Complex.I : ℂ) = 1 := by simp
  have h2 : (-(Real.pi : ℂ) * Complex.I * (1 / 2) ^ 2 / Complex.I) = -(Real.pi : ℂ) / 4 := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    ring
  have h3 : ((1 / 2 : ℂ) / Complex.I) = -(Complex.I / 2) := by
    rw [Complex.div_I]; ring
  have h4 : (-1 : ℂ) / Complex.I = Complex.I := by
    rw [Complex.div_I]; simp
  rw [h1, h2, h3, h4, Complex.one_cpow, jacobiTheta₂_neg_left] at h
  simpa using h

theorem OMA.aux_rpow (x : ℝ) :
    Real.exp (-Real.pi * Real.sqrt 1) ^ x = Real.exp (-Real.pi * x) := by
  rw [Real.sqrt_one, mul_one, ← Real.exp_mul]

theorem OMA.aux_term4 (n : ℤ) :
    (((-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ)
      = jacobiTheta₂_term n (1 / 2) Complex.I := by
  rw [jacobiTheta₂_term]
  have h : (2 * (Real.pi : ℂ) * Complex.I * n * (1 / 2) + Real.pi * Complex.I * n ^ 2 * Complex.I)
      = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + ((-Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination ((Real.pi : ℂ) * (n : ℂ) ^ 2) * Complex.I_sq
  rw [h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

theorem OMA.aux_term2 (n : ℤ) :
    ((Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)
      = Complex.exp (-(Real.pi : ℂ) / 4) * jacobiTheta₂_term n (Complex.I / 2) Complex.I := by
  rw [jacobiTheta₂_term, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (-((Real.pi : ℂ) * n + Real.pi * (n : ℂ) ^ 2)) * Complex.I_sq

theorem OMA.aux_summ2 :
    Summable (fun n : ℤ => Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) := by
  rw [← Complex.summable_ofReal]
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n (Complex.I / 2) Complex.I) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simp)
  have hs2 := hs.mul_left (Complex.exp (-(Real.pi : ℂ) / 4))
  refine hs2.congr (fun n => ?_)
  exact (OMA.aux_term2 n).symm

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have e2 : OMA.S_mo_454369.theta2 (Real.exp (-Real.pi * Real.sqrt 1))
      = ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by
    unfold OMA.S_mo_454369.theta2
    exact tsum_congr (fun n => OMA.aux_rpow _)
  have e4 : OMA.S_mo_454369.theta4 (Real.exp (-Real.pi * Real.sqrt 1))
      = ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
    unfold OMA.S_mo_454369.theta4
    exact tsum_congr (fun n => by rw [OMA.aux_rpow])
  have c4 : ((∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ)
      = jacobiTheta₂ (1 / 2) Complex.I := by
    rw [Complex.ofReal_tsum, jacobiTheta₂]
    exact tsum_congr OMA.aux_term4
  have c2 : ((∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)
      = Complex.exp (-(Real.pi : ℂ) / 4) * jacobiTheta₂ (Complex.I / 2) Complex.I := by
    rw [Complex.ofReal_tsum, jacobiTheta₂, ← tsum_mul_left]
    exact tsum_congr OMA.aux_term2
  have heq : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2))
      = ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by
    apply Complex.ofReal_injective
    rw [c4, c2, OMA.aux_fe]
  have hpos : 0 < ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2) :=
    OMA.aux_summ2.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [e4, e2, heq, div_self hpos.ne', sub_self]
