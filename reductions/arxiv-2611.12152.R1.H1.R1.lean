import OMAReductions.R_arxiv_2611_12152_R1

-- Reduction arxiv-2611.12152.R1.H1.R1 of step arxiv-2611.12152.R1.H1
-- Credit: @dreadloop

namespace OMA.R_arxiv_2611_12152_R1_H1_R1

open Complex
open OMA.R_arxiv_2611_12152_R1

private lemma eq_cpow_half_of_sq_eq_and_re_pos {N : ℕ} [NeZero N] {z : ℂ}
    (hz : z ^ 2 = (N : ℂ)) (hpos : 0 < z.re) :
    z = (N : ℂ) ^ (1 / 2 : ℂ) := by
  let s : ℂ := (N : ℂ) ^ (1 / 2 : ℂ)
  have hsqrt : s = (Real.sqrt N : ℂ) := by
    simpa only [Real.sqrt_eq_rpow, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (x := (N : ℝ)) (Nat.cast_nonneg N) (1 / 2 : ℝ)).symm
  have hs : s ^ 2 = (N : ℂ) := by
    rw [hsqrt]
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg N)
  have hsre : 0 < s.re := by
    rw [hsqrt]
    simp only [Complex.ofReal_re]
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rcases eq_or_eq_neg_of_sq_eq_sq z s (hz.trans hs.symm) with h | h
  · exact h
  · rw [h, Complex.neg_re] at hpos
    linarith

private lemma rootNumber_eq_one_of_even_of_gaussSum_re_pos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ * χ = 1)
    (hev : χ.Even) (hpos : 0 < (gaussSum χ ZMod.stdAddChar).re) :
    DirichletCharacter.rootNumber χ = 1 := by
  have hg : gaussSum χ ZMod.stdAddChar ^ 2 = (N : ℂ) := by
    rw [gaussSum_sq_of_primitive_quadratic hprim hsq, hev, one_mul]
  have hgeval := eq_cpow_half_of_sq_eq_and_re_pos hg hpos
  have hsne : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  unfold DirichletCharacter.rootNumber
  rw [if_pos hev, pow_zero, div_one, hgeval, div_self hsne]

private lemma rootNumber_eq_one_of_odd_of_gaussSum_im_pos {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hsq : χ * χ = 1)
    (hodd : χ.Odd) (hpos : 0 < (gaussSum χ ZMod.stdAddChar).im) :
    DirichletCharacter.rootNumber χ = 1 := by
  classical
  let g : ℂ := gaussSum χ ZMod.stdAddChar
  let s : ℂ := (N : ℂ) ^ (1 / 2 : ℂ)
  have hg : g ^ 2 = -(N : ℂ) := by
    dsimp [g]
    rw [gaussSum_sq_of_primitive_quadratic hprim hsq, hodd]
    simp
  have hz : (g / I) ^ 2 = (N : ℂ) := by
    rw [div_pow, hg, Complex.I_sq]
    simp
  have hpos' : 0 < (g / I).re := by
    simpa [Complex.div_I] using hpos
  have hzeval : g / I = s := eq_cpow_half_of_sq_eq_and_re_pos hz hpos'
  have hgeval : g = I * s := by
    rw [mul_comm]
    exact (div_eq_iff Complex.I_ne_zero).mp hzeval
  have hsne : s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  unfold DirichletCharacter.rootNumber
  change g / I ^ (if χ.Even then 0 else 1) / s = 1
  rw [if_neg hodd.not_even, pow_one, hgeval]
  field_simp

/-- The even quadratic Gauss sum is the positive real square root of its conductor. -/
def H1 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even →
      0 < (gaussSum χ ZMod.stdAddChar).re

/-- The odd quadratic Gauss sum is on the positive imaginary axis. -/
def H2 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Odd →
      0 < (gaussSum χ ZMod.stdAddChar).im

theorem main : H1 → H2 → OMA.R_arxiv_2611_12152_R1.H1 := by
  intro hEven hOdd N hN χ hprim hne hsq
  rcases χ.even_or_odd with hev | hodd
  · exact rootNumber_eq_one_of_even_of_gaussSum_re_pos hprim hsq hev
      (hEven N hN χ hprim hne hsq hev)
  · exact rootNumber_eq_one_of_odd_of_gaussSum_im_pos hprim hsq hodd
      (hOdd N hN χ hprim hne hsq hodd)

end OMA.R_arxiv_2611_12152_R1_H1_R1
