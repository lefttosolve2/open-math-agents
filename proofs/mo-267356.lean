import OMAStatements.S_mo_267356

namespace OMA.X_mo_267356

open OMA.S_mo_267356

theorem im_mob (a b c d : ℝ) (z : ℂ) (h : 0 < a * d - b * c) (hz : 0 < z.im) :
    0 < (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im := by
  rw [Complex.div_im]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, zero_mul, add_zero, sub_zero]
  have hN : 0 < Complex.normSq ((c : ℂ) * z + d) := by
    rw [Complex.normSq_pos]
    intro h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp at h1 h2
    rcases h1 with h1 | h1
    · subst h1; simp at h2; subst h2; simp at h
    · linarith
  rw [← sub_div]
  apply div_pos _ hN
  nlinarith

theorem den_ne (c d : ℝ) (z : ℂ) (hc : c ≠ 0) (hz : 0 < z.im) : (c : ℂ) * z + d ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  simp at h1
  rcases h1 with h1 | h1
  · exact hc h1
  · linarith

theorem step (p q r s : ℂ) (hq : q ≠ 0) (hs : s ≠ 0) (h4 : 4 * p + q ≠ 0)
    (e : p * s = r * (4 * p + q)) : p / q / (4 * (p / q) + 1) = r / s := by
  rw [show 4 * (p / q) + 1 = (4 * p + q) / q by rw [mul_div_assoc', div_add_one hq],
    div_div_div_cancel_right₀ hq, div_eq_div_iff h4 hs]
  linear_combination e

theorem X_main : ∀ f : ℂ → ℂ,
    (∀ z : ℂ, 0 < z.im → f (z + 1) = Complex.exp (2 * Real.pi * Complex.I / 8) * f z) →
    (∀ z : ℂ, 0 < z.im →
      f (z / (4 * z + 1)) = Complex.exp (2 * Real.pi * Complex.I / 8) * f z) →
    ∀ z : ℂ, 0 < z.im →
      heckeG f (z + 1) = Complex.exp (6 * Real.pi * Complex.I / 8) * heckeG f z ∧
      heckeG f (z / (4 * z + 1)) = Complex.exp (6 * Real.pi * Complex.I / 8) * heckeG f z := by
  intro f hT hU z hz
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 8) with hζ
  have pw : ∀ n : ℕ, Complex.exp (n * (2 * Real.pi * Complex.I / 8)) = ζ ^ n := fun n => by
    rw [hζ, ← Complex.exp_nat_mul]
  have z5 : Complex.exp (10 * Real.pi * Complex.I / 8) = ζ ^ 5 := by
    rw [← pw 5]; congr 1; push_cast; ring
  have z2 : Complex.exp (4 * Real.pi * Complex.I / 8) = ζ ^ 2 := by
    rw [← pw 2]; congr 1; push_cast; ring
  have z3 : Complex.exp (6 * Real.pi * Complex.I / 8) = ζ ^ 3 := by
    rw [← pw 3]; congr 1; push_cast; ring
  have z8 : ζ ^ 8 = 1 := by
    rw [← pw 8]
    rw [show ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I by
      push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  unfold heckeG
  rw [z5, z2, z3]
  constructor
  · -- translation
    have i3 : 0 < (3 * z).im := by simp; linarith
    have a1 := hT (3 * z) i3
    have a2 := hT (3 * z + 1) (by simp; linarith)
    have a3 := hT (3 * z + 1 + 1) (by simp; linarith)
    have b1 := hT (z / 3) (by simp; linarith)
    have e1 : 3 * (z + 1) = 3 * z + 1 + 1 + 1 := by ring
    have e2 : (z + 1 + 2) / 3 = z / 3 + 1 := by ring
    have e3 : (z + 1 + 1) / 3 = (z + 2) / 3 := by ring
    rw [e1, e2, e3, a3, a2, a1, b1]
    linear_combination (-f ((z + 1) / 3)) * z8
  · -- the parabolic generator at 0
    have d1 : (4 : ℂ) * z + 1 ≠ 0 := by
      have := den_ne 4 1 z (by norm_num) hz; push_cast at this; exact this
    have dm : (4 : ℂ) * z - 1 ≠ 0 := by
      have := den_ne 4 (-1) z (by norm_num) hz; push_cast at this
      rwa [← sub_eq_add_neg] at this
    have d8 : (8 : ℂ) * z + 1 ≠ 0 := by
      have := den_ne 8 1 z (by norm_num) hz; push_cast at this; exact this
    have d12 : (12 : ℂ) * z + 3 ≠ 0 := by
      have := den_ne 12 3 z (by norm_num) hz; push_cast at this; exact this
    have d1' : z * 4 + 1 ≠ 0 := by rwa [mul_comm] at d1
    have dm' : z * 4 - 1 ≠ 0 := by rwa [mul_comm] at dm
    have d8'' : z * 8 + 1 ≠ 0 := by rwa [mul_comm] at d8
    have d12' : z * 12 + 3 ≠ 0 := by rwa [mul_comm] at d12
    have d43 : z * 4 + 3 ≠ 0 := by
      have := den_ne 4 3 z (by norm_num) hz; push_cast at this; rwa [mul_comm] at this
    have d83 : z * 8 + 3 ≠ 0 := by
      have := den_ne 8 3 z (by norm_num) hz; push_cast at this; rwa [mul_comm] at this
    -- term 1: f (3 z') = f ((z+1)/3)
    set v : ℂ := -(z + 1) / (4 * z + 1) with hv
    have iv : 0 < v.im := by
      have := im_mob (-1) (-1) 4 1 z (by norm_num) hz
      convert this using 2; push_cast; ring
    have t1a := hT v iv
    have t1b := hU v iv
    have ev1 : v + 1 = 3 * (z / (4 * z + 1)) := by
      rw [hv]; field_simp; try ring
    have ev2 : v / (4 * v + 1) = (z + 1) / 3 := by
      have : 4 * v + 1 = -3 / (4 * z + 1) := by rw [hv]; field_simp; try ring
      rw [this, hv]; field_simp; try ring
    rw [ev1] at t1a
    rw [ev2] at t1b
    -- term 2: f (z'/3) = ζ^3 f (z/3)
    have w0 : 0 < (z / 3).im := by simp; linarith
    have u1 := hU (z / 3) w0
    have d4 : (4 : ℂ) * z + 3 ≠ 0 := by
      have := den_ne 4 3 z (by norm_num) hz; push_cast at this; exact this
    have d8' : (8 : ℂ) * z + 3 ≠ 0 := by
      have := den_ne 8 3 z (by norm_num) hz; push_cast at this; exact this
    have e1 : z / 3 / (4 * (z / 3) + 1) = z / (4 * z + 3) :=
      step z 3 z (4 * z + 3) (by norm_num) d4 d4 (by ring)
    have e2 : z / (4 * z + 3) / (4 * (z / (4 * z + 3)) + 1) = z / (8 * z + 3) :=
      step z (4 * z + 3) z (8 * z + 3) d4 d8' (by rw [show 4 * z + (4 * z + 3) = 8 * z + 3 by ring]; exact d8') (by ring)
    have e3 : z / (8 * z + 3) / (4 * (z / (8 * z + 3)) + 1) = z / (12 * z + 3) :=
      step z (8 * z + 3) z (12 * z + 3) d8' d12 (by rw [show 4 * z + (8 * z + 3) = 12 * z + 3 by ring]; exact d12) (by ring)
    rw [e1] at u1
    have ia1 : 0 < (z / (4 * z + 3)).im := by
      have := im_mob 1 0 4 3 z (by norm_num) hz
      convert this using 2; push_cast; ring
    have u2 := hU _ ia1
    rw [e2] at u2
    have ia2 : 0 < (z / (8 * z + 3)).im := by
      have := im_mob 1 0 8 3 z (by norm_num) hz
      convert this using 2; push_cast; ring
    have u3 := hU _ ia2
    rw [e3] at u3
    have ez : z / (4 * z + 1) / 3 = z / (12 * z + 3) := by
      rw [div_div]; congr 1; ring
    -- term 3: f ((z'+1)/3) = f ((z+2)/3)
    set p1 : ℂ := (z - 1) / 3 with hp1
    set p3 : ℂ := -3 * z / (4 * z - 1) with hp3
    set p5 : ℂ := (-5 * z - 1) / (8 * z + 1) with hp5
    have ip1 : 0 < p1.im := by rw [hp1]; simp; linarith
    have ip3 : 0 < p3.im := by
      have := im_mob (-3) 0 4 (-1) z (by norm_num) hz
      rw [hp3]; convert this using 2; push_cast; ring
    have ip5 : 0 < p5.im := by
      have := im_mob (-5) (-1) 8 1 z (by norm_num) hz
      convert this using 2; push_cast; ring
    have s1 := hT p1 ip1
    have s2 := hU p1 ip1
    have s3 := hT p3 ip3
    have s4 := hU p3 ip3
    have s5 := hT p5 ip5
    have s6 := hU p5 ip5
    have q1 : p1 + 1 = (z + 2) / 3 := by rw [hp1]; ring
    have q2 : p1 / (4 * p1 + 1) = p3 + 1 := by
      rw [hp1, step (z - 1) 3 (z - 1) (4 * z - 1) (by norm_num) dm
        (by rw [show 4 * (z - 1) + 3 = 4 * z - 1 by ring]; exact dm) (by ring), hp3, div_add_one dm]
      congr 1; ring
    have d8n : 4 * (-3 * z) + (4 * z - 1) ≠ 0 := by
      intro h; apply d8; linear_combination -h
    have q3 : p3 / (4 * p3 + 1) = p5 + 1 := by
      rw [hp3, step (-3 * z) (4 * z - 1) (3 * z) (8 * z + 1) dm d8 d8n (by ring), hp5, div_add_one d8]
      congr 1; ring
    have d12n : 4 * (-5 * z - 1) + (8 * z + 1) ≠ 0 := by
      intro h; apply d12; linear_combination -h
    have q4 : p5 / (4 * p5 + 1) = (z / (4 * z + 1) + 1) / 3 := by
      rw [hp5, step (-5 * z - 1) (8 * z + 1) (5 * z + 1) (12 * z + 3) d8 d12 d12n (by ring),
        div_add_one d1, div_div]
      congr 1 <;> ring
    rw [q1] at s1
    rw [q2] at s2
    rw [q3] at s4
    rw [q4] at s6
    -- term 4: f ((z'+2)/3) = ζ f (3 z)
    have i3 : 0 < (3 * z).im := by simp; linarith
    set y : ℂ := 3 * z + 1 with hy
    set r : ℂ := -(3 * z + 1) / (12 * z + 3) with hr
    have ir : 0 < r.im := by
      have := im_mob (-3) (-1) 12 3 z (by norm_num) hz
      convert this using 2; push_cast; ring
    have k1 := hT (3 * z) i3
    have k2 := hU r ir
    have k3 := hT r ir
    have m1 : r / (4 * r + 1) = y := by
      have : 4 * r + 1 = -1 / (12 * z + 3) := by rw [hr]; field_simp; try ring
      rw [this, hr, hy]; field_simp
    have m2 : r + 1 = (z / (4 * z + 1) + 2) / 3 := by
      rw [hr]; field_simp; try ring
    rw [m1] at k2
    rw [m2] at k3
    rw [ez, u3, u2, u1, t1a, k3]
    have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
    -- relations: f y = ζ f(3z) = ζ f r ; f((z+1)/3) = ζ f v
    have fv : f v = f ((z + 1) / 3) / ζ := by rw [t1b]; field_simp
    have fr : f r = f (3 * z) := by
      have h1 : ζ * f r = ζ * f (3 * z) := by rw [← k2, ← k1]
      exact mul_left_cancel₀ hζ0 h1
    -- term 3 chain
    have f6 : f ((z / (4 * z + 1) + 1) / 3) = f ((z + 2) / 3) := by
      have h1 : ζ * f p1 = f ((z + 2) / 3) := s1.symm
      have h2 : f (p3 + 1) = ζ * f p1 := s2
      have h3 : f (p3 + 1) = ζ * f p3 := s3
      have h4 : f (p5 + 1) = ζ * f p3 := s4
      have h5 : f (p5 + 1) = ζ * f p5 := s5
      have h6 : f ((z / (4 * z + 1) + 1) / 3) = ζ * f p5 := s6
      have g1 : f p3 = f p1 := mul_left_cancel₀ hζ0 (by rw [← h3, h2])
      have g2 : f p5 = f p3 := mul_left_cancel₀ hζ0 (by rw [← h5, h4])
      rw [h6, g2, g1, h1]
    rw [f6, fv, fr]
    field_simp
    linear_combination (-f ((z + 1) / 3)) * z8

end OMA.X_mo_267356

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := OMA.X_mo_267356.X_main
