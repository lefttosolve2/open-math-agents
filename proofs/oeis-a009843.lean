import OMAStatements.S_oeis_a009843

-- Problem: OEIS A009843: expansion of the e.g.f. x / cos(x) (odd powers only)
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a009843.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A009843

open PowerSeries
noncomputable section

private def bgen (t : ℚ) : PowerSeries ℚ :=
  mk fun n => (Polynomial.bernoulli n).eval t / n.factorial

private theorem bgen_eq (t : ℚ) :
    bgen t * (exp ℚ - 1) = X * rescale t (exp ℚ) := by
  convert Polynomial.bernoulli_generating_function t using 2
  ext n
  simp [bgen, Polynomial.aeval_def, Algebra.smul_def, div_eq_inv_mul]

private def cscale (s : PowerSeries ℚ) : PowerSeries ℂ :=
  rescale (4 * Complex.I) (s.map (algebraMap ℚ ℂ))

private def ep (z : ℂ) : PowerSeries ℂ := rescale z (exp ℂ)

private theorem ep_add (a b : ℂ) : ep a * ep b = ep (a+b) :=
  exp_mul_exp_eq_exp_add a b

private theorem bscale_eq (t : ℚ) :
    cscale (bgen t) * (ep (4 * Complex.I) - 1) =
      C (4 * Complex.I) * X * ep ((t : ℂ) * (4 * Complex.I)) := by
  have h := congrArg (fun f : PowerSeries ℚ =>
    rescale (4 * Complex.I) (f.map (algebraMap ℚ ℂ))) (bgen_eq t)
  simpa only [cscale, ep, map_mul, map_one, map_sub, map_exp, map_X,
    rescale_X, ← rescale_map, rescale_rescale, eq_ratCast] using h

private theorem cos_ep : ep Complex.I + ep (-Complex.I) = 2 * cos ℂ := by
  rw [two_mul]
  ext m
  rcases Nat.even_or_odd m with ⟨k,hk⟩|⟨k,hk⟩
  · obtain rfl : m = 2*k := by omega
    simp [ep, coeff_rescale, cos, pow_mul, Complex.I_sq, div_eq_mul_inv]
  · subst m
    simp [ep, coeff_rescale, cos, pow_add, pow_mul, Complex.I_sq]

private theorem ep_pow (k : ℕ) : ep Complex.I ^ k = ep ((k : ℂ)*Complex.I) := by
  induction k with
  | zero => simp [ep]
  | succ k ih => rw [pow_succ, ih, ep_add, Nat.cast_succ, add_mul, one_mul]

private theorem e_nonzero : ep Complex.I ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [ep, coeff_rescale] at this

private theorem e_sq_ne : ep Complex.I ^ 2 - 1 ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  rw [ep_pow] at this
  simp [ep, coeff_rescale, coeff_one, Complex.I_ne_zero] at this

private def bd : PowerSeries ℂ := cscale (bgen (1 / 4)) - cscale (bgen (3 / 4))

private theorem bd_identity : bd * (2 * cos ℂ) = -(C (4 * Complex.I) * X) := by
  let e := ep Complex.I
  have h₁ := bscale_eq (1/4)
  have h₃ := bscale_eq (3/4)
  have h4 : ep (4 * Complex.I) = e^4 := (ep_pow 4).symm
  have h3 : ep (3 * Complex.I) = e^3 := (ep_pow 3).symm
  have u₁ : (((1/4 : ℚ) : ℂ) * (4*Complex.I)) = Complex.I := by norm_num; ring
  have u₃ : (((3/4 : ℚ) : ℂ) * (4*Complex.I)) = 3*Complex.I := by norm_num; ring
  rw [h4, u₁] at h₁
  rw [h4, u₃, h3] at h₃
  have h : bd * (e ^ 2 + 1) = -(C (4*Complex.I) * X * e) := by
    apply mul_right_cancel₀ e_sq_ne
    change bd * (e^2+1) * (e^2-1) = _ * (e^2-1)
    dsimp only [bd]
    linear_combination h₁ - h₃
  have he : ep (-Complex.I) * e = 1 := by rw [show e = ep Complex.I from rfl, ep_add]; simp [ep]
  apply mul_right_cancel₀ e_nonzero
  rw [← cos_ep]
  change bd * (e + ep (-Complex.I)) * e = _
  calc _ = bd * (e^2 + 1) := by rw [mul_assoc, add_mul, he]; ring
       _ = _ := by rw [h]; ring

private theorem bd_coeff (n : ℕ) :
    coeff (2*n+1) bd = (4 * Complex.I)^(2*n+1) *
      (2 * (↑((Polynomial.bernoulli (2*n+1)).eval (1/4 : ℚ)) : ℂ) /
        ((2*n+1).factorial : ℂ)) := by
  have hb := Polynomial.bernoulli_eval_one_sub (2*n+1) (1/4)
  norm_num [pow_succ, pow_mul] at hb
  simp [bd, cscale, coeff_rescale, coeff_map, bgen, hb]
  ring

theorem bernoulli_signed (n : ℕ) :
    (-1 : ℚ)^(n+1) * 4^(2*n+1) * (Polynomial.bernoulli (2*n+1)).eval (1/4) =
      OMA.S_oeis_a009843.a n := by
  let φ := algebraMap ℚ ℂ
  let s := ((cos ℚ)⁻¹).map φ
  have hu : constantCoeff (cos ℚ) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]
  have hcancel : cos ℂ * s = 1 := by
    have h := congrArg (map φ) (PowerSeries.mul_inv_cancel (cos ℚ) hu)
    simpa [s] using h
  have hid : bd + bd = -(C (4 * Complex.I) * (X * s)) := by
    have h := congrArg (fun p : PowerSeries ℂ => p * s) bd_identity
    calc bd + bd = bd * (2 * cos ℂ) * s := by rw [mul_assoc, mul_assoc (2 : PowerSeries ℂ), hcancel]; ring
         _ = _ := by convert h using 1; ring
  have hn := congrArg (coeff (2*n+1)) hid
  simp only [map_add, map_neg, coeff_C_mul, coeff_succ_X_mul, s, coeff_map, φ,
    eq_ratCast, bd_coeff] at hn
  have hf : ((2*n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*n+1)
  field_simp [hf] at hn
  have hp : (4*Complex.I)^(2*n+1) = (4 : ℂ)^(2*n+1) * ((-1)^n * Complex.I) := by
    rw [mul_pow, pow_succ Complex.I, pow_mul, Complex.I_sq]
  rw [hp] at hn
  apply Rat.cast_injective (α := ℂ)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat,
    OMA.S_oeis_a009843.a, coeff_succ_X_mul, Rat.cast_natCast, pow_succ (-1 : ℂ)]
  linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring)) (Complex.I / 4) * hn

end

theorem cos_zero : constantCoeff (cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [cos]

theorem sin_zero : constantCoeff (sin ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [sin]

theorem deriv_sin : derivative ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  by_cases h : Even n
  · have h' : ¬ Even (n+1) := by simp only [Nat.even_iff] at h ⊢; omega
    simp only [sin, cos, coeff_mk, if_pos h, if_neg h', Algebra.algebraMap_self_apply,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show (n+1)/2 = n/2 by obtain ⟨k,hk⟩ := h; omega]
    field_simp
  · have h' : Even (n+1) := by simp only [Nat.even_iff] at h ⊢; omega
    simp [sin, cos, h, h']

theorem deriv_cos : derivative ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  by_cases h : Even n
  · have h' : ¬ Even (n+1) := by simp only [Nat.even_iff] at h ⊢; omega
    simp [sin, cos, h, h']
  · have h' : Even (n+1) := by simp only [Nat.even_iff] at h ⊢; omega
    simp only [sin, cos, coeff_mk, if_neg h, if_pos h', Algebra.algebraMap_self_apply,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show (n+1)/2 = n/2+1 by simp only [Nat.even_iff] at h; omega, pow_succ]
    field_simp

noncomputable def secant : PowerSeries ℚ := (cos ℚ)⁻¹
noncomputable def tangent : PowerSeries ℚ := sin ℚ * secant

theorem deriv_secant : derivative ℚ secant = secant * tangent := by
  simp only [secant, tangent, derivative_inv', deriv_cos]
  ring

theorem deriv_tangent : derivative ℚ tangent = 1 + tangent ^ 2 := by
  unfold tangent
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_sin, deriv_secant,
    mul_comm secant (cos ℚ), show cos ℚ * secant = 1 from
      PowerSeries.mul_inv_cancel _ (by rw [cos_zero]; decide)]
  unfold tangent
  ring

noncomputable def family (k : ℕ) : PowerSeries ℚ := secant * tangent ^ k

theorem deriv_family (k : ℕ) : derivative ℚ (family k) =
    k • family (k-1) + (k+1) • family (k+1) := by
  cases k with
  | zero => simp [family, deriv_secant]
  | succ k =>
    rw [family, Derivation.leibniz, derivative_pow, deriv_tangent, deriv_secant]
    simp only [family, smul_eq_mul, Nat.add_one_sub_one, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    ring

def counts : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => k * counts n (k-1) + (k+1) * counts n (k+1)

theorem coeff_family (n k : ℕ) :
    (n.factorial : ℚ) * coeff n (family k) = counts n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [family, counts, secant, tangent, coeff_zero_eq_constantCoeff,
      constantCoeff_inv, cos_zero, sin_zero]
  | succ n ih =>
    have h := congrArg (coeff n) (deriv_family k)
    rw [coeff_derivative, map_add, map_nsmul, map_nsmul] at h
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    simp only [counts, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [← ih (k+1), ← ih (k-1)]
    linear_combination (n.factorial : ℚ) * h

theorem odd_counts (n : ℕ) : Odd (counts (2*n) 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + counts (2*n) 2, ?_⟩
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [counts, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.reduceSub,
      Nat.reduceAdd, hk]
    omega

theorem a_eq_count (n : ℕ) :
    OMA.S_oeis_a009843.a n = ((2*n+1) * counts (2*n) 0 : ℕ) := by
  have h := coeff_family (2*n) 0
  simp only [family, pow_zero, mul_one, secant] at h
  rw [OMA.S_oeis_a009843.a, coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul,
    mul_assoc, h]
  push_cast
  ring

theorem numerator_of_signed (u j m : ℕ) (b : ℚ) (hu : Odd u)
    (h : (-1 : ℚ)^j * 4^m * b = u) : (|b|).num = (u : ℤ) := by
  have av := congrArg abs h
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (show (0 : ℚ) ≤ 4 by decide), abs_of_nonneg (show (0 : ℚ) ≤ u by positivity)] at av
  have hb : |b| = (u : ℚ) / 4^m := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using av
  rw [hb]
  have hc : Nat.Coprime u (4^m) :=
    (show Nat.Coprime u 4 by simpa using hu.coprime_two_right.pow_right 2).pow_right m
  have hn := Rat.num_div_eq_of_coprime (a := (u : ℤ)) (b := ((4^m : ℕ) : ℤ))
    (by positivity) (by simpa using hc)
  simpa using hn

end A009843

theorem OMA.solution : type_of% @OMA.S_oeis_a009843.main := by
  intro n
  let u := (2*n+1) * A009843.counts (2*n) 0
  have ha : OMA.S_oeis_a009843.a n = (u : ℚ) := A009843.a_eq_count n
  have hu : Odd u := (show Odd (2*n+1) from ⟨n, rfl⟩).mul (A009843.odd_counts n)
  have hn := A009843.numerator_of_signed u (n+1) (2*n+1) _ hu
    ((A009843.bernoulli_signed n).trans ha)
  rw [ha, hn]
  norm_cast
