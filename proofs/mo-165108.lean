import OMAStatements.S_mo_165108
import Mathlib

/-!
# Proof of MO 165108: Factorization of `(x^3 + y^3 + z^3)^3 - 27 x^3 y^3 z^3`

Let `ω = exp(2πi/3)`, so `ω^3 = 1` and `1 + ω + ω^2 = 0`. Using the identity
`a^3 + b^3 + c^3 - 3abc = (a + b + c)(a + ωb + ω^2 c)(a + ω^2 b + ωc)` for `(x, y, z)`,
`(x, ωy, z)`, and `(x, ω^2 y, z)`, and multiplying the three cubics
`(S - 3xyz)(S - 3ωxyz)(S - 3ω^2 xyz) = S^3 - 27 x^3 y^3 z^3`, gives all nine factors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_ne1 : ω ≠ 1 := by
    intro h
    dsimp [ω] at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have him : (2 * (Real.pi : ℂ) * Complex.I / 3).im = (k * (2 * Real.pi * Complex.I)).im :=
      congrArg Complex.im hk
    simp only [Complex.div_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, sub_zero,
      mul_one, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat] at him
    have hk_eq : (1 : ℝ) = 3 * k :=
      mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h1 : (1 : ℤ) = 3 * k := by exact_mod_cast hk_eq
    omega
  have hcycl : 1 + ω + ω ^ 2 = 0 := by
    have hmul : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      calc
        (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hω3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hωsum : ω + ω ^ 2 = -1 := by linear_combination hcycl
  have hω4 : ω ^ 4 = ω := by calc
    ω ^ 4 = ω * ω ^ 3 := by ring
    _ = ω := by rw [hω3, mul_one]
  have hcubic : ∀ a b c : ℂ,
      (a + b + c) * (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c) =
        a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
    intro a b c
    have hquad : (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c) =
        a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c := by
      calc
        (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c)
            = a ^ 2 + ω ^ 3 * (b ^ 2 + c ^ 2) + (ω + ω ^ 2) * (a * b + a * c) +
                (ω ^ 2 + ω ^ 4) * (b * c) := by ring
        _ = a ^ 2 + 1 * (b ^ 2 + c ^ 2) + (-1) * (a * b + a * c) + (-1) * (b * c) := by
          rw [hω3, hω4, hωsum, add_comm (ω ^ 2) ω, hωsum]
        _ = a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c := by ring
    rw [mul_assoc, hquad]
    ring
  have hdiff3 : ∀ S T : ℂ,
      (S - 3 * T) * (S - 3 * ω * T) * (S - 3 * ω ^ 2 * T) = S ^ 3 - 27 * T ^ 3 := by
    intro S T
    calc
      (S - 3 * T) * (S - 3 * ω * T) * (S - 3 * ω ^ 2 * T)
          = S ^ 3 - 3 * (1 + ω + ω ^ 2) * S ^ 2 * T +
              9 * (ω + ω ^ 2 + ω ^ 3) * S * T ^ 2 - 27 * ω ^ 3 * T ^ 3 := by ring
      _ = S ^ 3 - 3 * 0 * S ^ 2 * T + 9 * (ω + ω ^ 2 + 1) * S * T ^ 2 - 27 * 1 * T ^ 3 := by
        rw [hcycl, hω3]
      _ = S ^ 3 - 27 * T ^ 3 := by
        have hz : ω + ω ^ 2 + 1 = 0 := by linear_combination hcycl
        rw [hz]
        ring
  have hf1 : x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      (x + y + z) * (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z) :=
    (hcubic x y z).symm
  have hf2 : x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω * (x * y * z) =
      (x + ω * y + z) * (x + ω ^ 2 * y + ω ^ 2 * z) * (x + y + ω * z) := by
    have h := hcubic x (ω * y) z
    have hy3 : (ω * y) ^ 3 = y ^ 3 := by rw [mul_pow, hω3, one_mul]
    have hωy : ω * (ω * y) = ω ^ 2 * y := by ring
    have hω2y : ω ^ 2 * (ω * y) = y := by calc
      ω ^ 2 * (ω * y) = ω ^ 3 * y := by ring
      _ = y := by rw [hω3, one_mul]
    rw [hy3, hωy, hω2y] at h
    calc
      x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω * (x * y * z)
          = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * (ω * y) * z := by ring
      _ = (x + ω * y + z) * (x + ω ^ 2 * y + ω ^ 2 * z) * (x + y + ω * z) := h.symm
  have hf3 : x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω ^ 2 * (x * y * z) =
      (x + ω ^ 2 * y + z) * (x + y + ω ^ 2 * z) * (x + ω * y + ω * z) := by
    have h := hcubic x (ω ^ 2 * y) z
    have hy3 : (ω ^ 2 * y) ^ 3 = y ^ 3 := by
      calc
        (ω ^ 2 * y) ^ 3 = (ω ^ 3) ^ 2 * y ^ 3 := by ring
        _ = y ^ 3 := by rw [hω3]; ring
    have hωy : ω * (ω ^ 2 * y) = y := by calc
      ω * (ω ^ 2 * y) = ω ^ 3 * y := by ring
      _ = y := by rw [hω3, one_mul]
    have hω2y : ω ^ 2 * (ω ^ 2 * y) = ω * y := by calc
      ω ^ 2 * (ω ^ 2 * y) = ω ^ 4 * y := by ring
      _ = ω * y := by rw [hω4]
    rw [hy3, hωy, hω2y] at h
    calc
      x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω ^ 2 * (x * y * z)
          = x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * (ω ^ 2 * y) * z := by ring
      _ = (x + ω ^ 2 * y + z) * (x + y + ω ^ 2 * z) * (x + ω * y + ω * z) := h.symm
  dsimp [OMA.S_mo_165108.F]
  have hrhs : (∏ i : Fin 3, ∏ j : Fin 3,
      (x + ω ^ (i : ℕ) * y + ω ^ (j : ℕ) * z)) =
      ((x + y + z) * (x + ω * y + ω ^ 2 * z) * (x + ω ^ 2 * y + ω * z)) *
      ((x + ω * y + z) * (x + ω ^ 2 * y + ω ^ 2 * z) * (x + y + ω * z)) *
      ((x + ω ^ 2 * y + z) * (x + y + ω ^ 2 * z) * (x + ω * y + ω * z)) := by
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul]
    ring
  rw [hrhs, ← hf1, ← hf2, ← hf3]
  have hL := hdiff3 (x ^ 3 + y ^ 3 + z ^ 3) (x * y * z)
  calc
    (x ^ 3 + y ^ 3 + z ^ 3) ^ 3 - 27 * x ^ 3 * y ^ 3 * z ^ 3
        = (x ^ 3 + y ^ 3 + z ^ 3) ^ 3 - 27 * (x * y * z) ^ 3 := by ring
    _ = (x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z)) *
          (x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω * (x * y * z)) *
          (x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω ^ 2 * (x * y * z)) := hL.symm
    _ = (x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z) *
          (x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω * (x * y * z)) *
          (x ^ 3 + y ^ 3 + z ^ 3 - 3 * ω ^ 2 * (x * y * z)) := by ring
