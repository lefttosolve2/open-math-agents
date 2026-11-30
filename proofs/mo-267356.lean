import OMAStatements.S_mo_267356
import Mathlib

/-!
# MathOverflow 267356: a Hecke-type operator that changes the character

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/267356

Pure Möbius bookkeeping.  With `ζ = e^{2πi/8}`, `ζ^8 = 1`, the four terms of `g` are permuted
by `z ↦ z+1` and `z ↦ z/(4z+1)`; each term is moved by a word in `T`, `R` and their inverses,
and the characters add up to `ζ^3`.
-/

namespace OMA.P267356

lemma ne1 (u : ℂ) (a b : ℝ) (ha : a ≠ 0) (h : 0 < u.im) : (a : ℂ) * u + b ≠ 0 := by
  intro h0
  have hi : a * u.im = 0 := by
    have := congrArg Complex.im h0
    simpa using this
  exact (mul_ne_zero ha h.ne') hi

lemma imlin (u : ℂ) (a b : ℝ) (ha : 0 < a) (h : 0 < u.im) : 0 < ((a : ℂ) * u + b).im := by
  have e : ((a : ℂ) * u + b).im = a * u.im := by simp
  rw [e]; exact mul_pos ha h

lemma impos (u : ℂ) (c : ℝ) (hc : c ≠ 0) (h : 0 < u.im) : 0 < (u / ((c : ℂ) * u + 1)).im := by
  have hn : (c : ℂ) * u + 1 ≠ 0 := by
    have := ne1 u c 1 hc h
    simpa using this
  have hpos := Complex.normSq_pos.mpr hn
  have e : ((c : ℂ) * u + 1).re = c * u.re + 1 := by simp
  have e2 : ((c : ℂ) * u + 1).im = c * u.im := by simp
  have key : (u / ((c : ℂ) * u + 1)).im = u.im / Complex.normSq ((c : ℂ) * u + 1) := by
    rw [Complex.div_im, e, e2]; ring
  rw [key]; exact div_pos h hpos

lemma nz (u : ℂ) (a b : ℝ) (ha : a ≠ 0) (h : 0 < u.im) (x : ℂ) (hx : x = (a : ℂ) * u + b) :
    x ≠ 0 := by
  rw [hx]; exact ne1 u a b ha h

lemma impos4 (u : ℂ) (h : 0 < u.im) : 0 < (u / (4 * u + 1)).im := by
  have := impos u 4 (by norm_num) h
  have e : u / (4 * u + 1) = u / (((4 : ℝ) : ℂ) * u + 1) := by push_cast; ring
  rw [e]; exact this

lemma impos8 (u : ℂ) (h : 0 < u.im) : 0 < (u / (8 * u + 1)).im := by
  have := impos u 8 (by norm_num) h
  have e : u / (8 * u + 1) = u / (((8 : ℝ) : ℂ) * u + 1) := by push_cast; ring
  rw [e]; exact this

lemma imposm4 (u : ℂ) (h : 0 < u.im) : 0 < (u / (1 - 4 * u)).im := by
  have := impos u (-4) (by norm_num) h
  have e : u / (1 - 4 * u) = u / (((-4 : ℝ) : ℂ) * u + 1) := by
    congr 1; push_cast; ring
  rw [e]; exact this

section
variable {f : ℂ → ℂ} {ζ : ℂ}
  (hT : ∀ z : ℂ, 0 < z.im → f (z + 1) = ζ * f z)
  (hR : ∀ z : ℂ, 0 < z.im → f (z / (4 * z + 1)) = ζ * f z)
include hT hR

/-- `T R⁻¹` has trivial character. -/
lemma hS (u : ℂ) (hu : 0 < u.im) : f (u / (1 - 4 * u) + 1) = f u := by
  have h1 : 1 - 4 * u ≠ 0 := nz u (-4) 1 (by norm_num) hu _ (by push_cast; ring)
  have h1' := h1
  rw [mul_comm] at h1'
  have hv := imposm4 u hu
  have a := hT _ hv
  have b := hR _ hv
  have e : u / (1 - 4 * u) / (4 * (u / (1 - 4 * u)) + 1) = u := by
    have h2 : 4 * (u / (1 - 4 * u)) + 1 = 1 / (1 - 4 * u) := by
      first | (field_simp; ring) | field_simp
    rw [h2]; field_simp
  rw [e] at b
  rw [a, b]

/-- `R T⁻¹` has trivial character. -/
lemma hP (u : ℂ) (hu : 0 < u.im) : f ((u - 1) / (4 * u - 3)) = f u := by
  have hu1 : 0 < (u - 1).im := by simpa using hu
  have a := hT _ hu1
  have b := hR _ hu1
  rw [sub_add_cancel] at a
  rw [show 4 * (u - 1) + 1 = 4 * u - 3 by ring] at b
  rw [b, a]

lemma hP2 (u : ℂ) (hu : 0 < u.im) : f ((3 * u - 2) / (8 * u - 5)) = f u := by
  have h1 : 4 * u - 3 ≠ 0 := nz u 4 (-3) (by norm_num) hu _ (by push_cast; ring)
  have h1' := h1
  rw [mul_comm] at h1'
  have h2 : 8 * u - 5 ≠ 0 := nz u 8 (-5) (by norm_num) hu _ (by push_cast; ring)
  have h2' := h2
  rw [mul_comm] at h2'
  have hp : 0 < ((u - 1) / (4 * u - 3)).im := by
    have := impos4 (u - 1) (by simpa using hu)
    rw [show 4 * (u - 1) + 1 = 4 * u - 3 by ring] at this
    exact this
  have a := hP hT hR _ hp
  have b := hP hT hR u hu
  have e : ((u - 1) / (4 * u - 3) - 1) / (4 * ((u - 1) / (4 * u - 3)) - 3)
      = (3 * u - 2) / (8 * u - 5) := by
    have x : (u - 1) / (4 * u - 3) - 1 = -(3 * u - 2) / (4 * u - 3) := by
      first | (field_simp; ring) | field_simp
    have y : 4 * ((u - 1) / (4 * u - 3)) - 3 = -(8 * u - 5) / (4 * u - 3) := by
      first | (field_simp; ring) | field_simp
    rw [x, y]
    first | (field_simp; ring) | field_simp
  rw [e] at a
  rw [a, b]

lemma hP3 (u : ℂ) (hu : 0 < u.im) : f ((5 * u - 3) / (12 * u - 7)) = f u := by
  have h1 : 4 * u - 3 ≠ 0 := nz u 4 (-3) (by norm_num) hu _ (by push_cast; ring)
  have h1' := h1
  rw [mul_comm] at h1'
  have h3 : 12 * u - 7 ≠ 0 := nz u 12 (-7) (by norm_num) hu _ (by push_cast; ring)
  have h3' := h3
  rw [mul_comm] at h3'
  have hp : 0 < ((u - 1) / (4 * u - 3)).im := by
    have := impos4 (u - 1) (by simpa using hu)
    rw [show 4 * (u - 1) + 1 = 4 * u - 3 by ring] at this
    exact this
  have a := hP2 hT hR _ hp
  have b := hP hT hR u hu
  have e : (3 * ((u - 1) / (4 * u - 3)) - 2) / (8 * ((u - 1) / (4 * u - 3)) - 5)
      = (5 * u - 3) / (12 * u - 7) := by
    have x : 3 * ((u - 1) / (4 * u - 3)) - 2 = -(5 * u - 3) / (4 * u - 3) := by
      first | (field_simp; ring) | field_simp
    have y : 8 * ((u - 1) / (4 * u - 3)) - 5 = -(12 * u - 7) / (4 * u - 3) := by
      first | (field_simp; ring) | field_simp
    rw [x, y]
    first | (field_simp; ring) | field_simp
  rw [e] at a
  rw [a, b]

lemma hR2 (u : ℂ) (hu : 0 < u.im) : f (u / (8 * u + 1)) = ζ ^ 2 * f u := by
  have h1 : 4 * u + 1 ≠ 0 := nz u 4 1 (by norm_num) hu _ (by push_cast; ring)
  have h1' := h1
  rw [mul_comm] at h1'
  have h2 : 8 * u + 1 ≠ 0 := nz u 8 1 (by norm_num) hu _ (by push_cast; ring)
  have h2' := h2
  rw [mul_comm] at h2'
  have a := hR _ (impos4 u hu)
  have b := hR u hu
  have e : u / (4 * u + 1) / (4 * (u / (4 * u + 1)) + 1) = u / (8 * u + 1) := by
    have y : 4 * (u / (4 * u + 1)) + 1 = (8 * u + 1) / (4 * u + 1) := by
      first | (field_simp; ring) | field_simp
    rw [y]
    first | (field_simp; ring) | field_simp
  rw [e] at a
  rw [a, b]; ring

lemma hR3 (u : ℂ) (hu : 0 < u.im) : f (u / (12 * u + 1)) = ζ ^ 3 * f u := by
  have h2 : 8 * u + 1 ≠ 0 := nz u 8 1 (by norm_num) hu _ (by push_cast; ring)
  have h2' := h2
  rw [mul_comm] at h2'
  have h3 : 12 * u + 1 ≠ 0 := nz u 12 1 (by norm_num) hu _ (by push_cast; ring)
  have h3' := h3
  rw [mul_comm] at h3'
  have a := hR _ (impos8 u hu)
  have b := hR2 hT hR u hu
  have e : u / (8 * u + 1) / (4 * (u / (8 * u + 1)) + 1) = u / (12 * u + 1) := by
    have y : 4 * (u / (8 * u + 1)) + 1 = (12 * u + 1) / (8 * u + 1) := by
      first | (field_simp; ring) | field_simp
    rw [y]
    first | (field_simp; ring) | field_simp
  rw [e] at a
  rw [a, b]; ring

lemma coreT (h8 : ζ ^ 8 = 1) (z : ℂ) (hz : 0 < z.im) :
    f (3 * (z + 1)) + f ((z + 1) / 3) + ζ ^ 5 * f ((z + 1 + 1) / 3) + ζ ^ 2 * f ((z + 1 + 2) / 3)
      = ζ ^ 3 * (f (3 * z) + f (z / 3) + ζ ^ 5 * f ((z + 1) / 3) + ζ ^ 2 * f ((z + 2) / 3)) := by
  have i0 : 0 < (3 * z).im := by
    have := imlin z 3 0 (by norm_num) hz
    rw [show 3 * z = ((3 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) by push_cast; ring]; exact this
  have i1 : 0 < (3 * z + 1).im := by
    have := imlin z 3 1 (by norm_num) hz
    rw [show 3 * z + 1 = ((3 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) by push_cast; ring]; exact this
  have i2 : 0 < (3 * z + 1 + 1).im := by
    have := imlin z 3 2 (by norm_num) hz
    rw [show 3 * z + 1 + 1 = ((3 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ) by push_cast; ring]; exact this
  have i3 : 0 < (z / 3).im := by
    have := imlin z (1 / 3) 0 (by norm_num) hz
    rw [show z / 3 = ((1 / 3 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) by push_cast; ring]; exact this
  have a0 := hT _ i0
  have a1 := hT _ i1
  have a2 := hT _ i2
  have a3 := hT _ i3
  have t0 : f (3 * (z + 1)) = ζ ^ 3 * f (3 * z) := by
    rw [show 3 * (z + 1) = 3 * z + 1 + 1 + 1 by ring, a2, a1, a0]; ring
  have t3 : f ((z + 1 + 2) / 3) = ζ * f (z / 3) := by
    rw [show (z + 1 + 2) / 3 = z / 3 + 1 by ring, a3]
  rw [t0, t3, show (z + 1 + 1) / 3 = (z + 2) / 3 by ring]
  linear_combination (-(f ((z + 1) / 3))) * h8

lemma coreR (h8 : ζ ^ 8 = 1) (z : ℂ) (hz : 0 < z.im) :
    f (3 * (z / (4 * z + 1))) + f (z / (4 * z + 1) / 3)
        + ζ ^ 5 * f ((z / (4 * z + 1) + 1) / 3) + ζ ^ 2 * f ((z / (4 * z + 1) + 2) / 3)
      = ζ ^ 3 * (f (3 * z) + f (z / 3) + ζ ^ 5 * f ((z + 1) / 3) + ζ ^ 2 * f ((z + 2) / 3)) := by
  have hd : 4 * z + 1 ≠ 0 := nz z 4 1 (by norm_num) hz _ (by push_cast; ring)
  have hd' := hd
  rw [mul_comm] at hd'
  have i0 : 0 < (3 * z).im := by
    have := imlin z 3 0 (by norm_num) hz
    rw [show 3 * z = ((3 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) by push_cast; ring]; exact this
  have i0' : 0 < (3 * z + 1).im := by
    have := imlin z 3 1 (by norm_num) hz
    rw [show 3 * z + 1 = ((3 : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) by push_cast; ring]; exact this
  have i1 : 0 < (z / 3).im := by
    have := imlin z (1 / 3) 0 (by norm_num) hz
    rw [show z / 3 = ((1 / 3 : ℝ) : ℂ) * z + ((0 : ℝ) : ℂ) by push_cast; ring]; exact this
  have i2 : 0 < ((z + 1) / 3).im := by
    have := imlin z (1 / 3) (1 / 3) (by norm_num) hz
    rw [show (z + 1) / 3 = ((1 / 3 : ℝ) : ℂ) * z + ((1 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact this
  have i3 : 0 < ((z + 2) / 3).im := by
    have := imlin z (1 / 3) (2 / 3) (by norm_num) hz
    rw [show (z + 2) / 3 = ((1 / 3 : ℝ) : ℂ) * z + ((2 / 3 : ℝ) : ℂ) by push_cast; ring]
    exact this
  -- term 0
  have e0 : f (3 * (z / (4 * z + 1))) = f ((z + 1) / 3) := by
    have a := hS hT hR _ i2
    have hq : 1 - 4 * ((z + 1) / 3) = -(4 * z + 1) / 3 := by ring
    have e : (z + 1) / 3 / (1 - 4 * ((z + 1) / 3)) + 1 = 3 * (z / (4 * z + 1)) := by
      rw [hq]
      first | (field_simp; ring) | field_simp
    rw [e] at a; exact a
  -- term 1
  have e1 : f (z / (4 * z + 1) / 3) = ζ ^ 3 * f (z / 3) := by
    have a := hR3 hT hR _ i1
    have e : z / 3 / (12 * (z / 3) + 1) = z / (4 * z + 1) / 3 := by
      rw [show 12 * (z / 3) + 1 = 4 * z + 1 by ring]; ring
    rw [e] at a; exact a
  -- term 2
  have e2 : f ((z / (4 * z + 1) + 1) / 3) = f ((z + 2) / 3) := by
    have a := hP3 hT hR _ i3
    have e : (5 * ((z + 2) / 3) - 3) / (12 * ((z + 2) / 3) - 7) = (z / (4 * z + 1) + 1) / 3 := by
      rw [show 12 * ((z + 2) / 3) - 7 = 4 * z + 1 by ring]
      first | (field_simp; ring) | field_simp
    rw [e] at a; exact a
  -- term 3
  have e3 : f ((z / (4 * z + 1) + 2) / 3) = ζ * f (3 * z) := by
    have a := hS hT hR _ i0'
    have b := hT _ i0
    have hq : 1 - 4 * (3 * z + 1) = -(3 * (4 * z + 1)) := by ring
    have e : (3 * z + 1) / (1 - 4 * (3 * z + 1)) + 1 = (z / (4 * z + 1) + 2) / 3 := by
      rw [hq]
      first | (field_simp; ring) | field_simp
    rw [e] at a; rw [a, b]
  rw [e0, e1, e2, e3]
  linear_combination (-(f ((z + 1) / 3))) * h8

end

end OMA.P267356

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  intro f hT hR z hz
  have h8 : Complex.exp (2 * Real.pi * Complex.I / 8) ^ 8 = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have h10 : Complex.exp (10 * Real.pi * Complex.I / 8)
      = Complex.exp (2 * Real.pi * Complex.I / 8) ^ 5 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : Complex.exp (4 * Real.pi * Complex.I / 8)
      = Complex.exp (2 * Real.pi * Complex.I / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h6 : Complex.exp (6 * Real.pi * Complex.I / 8)
      = Complex.exp (2 * Real.pi * Complex.I / 8) ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [OMA.S_mo_267356.heckeG]
  rw [h10, h4, h6]
  exact ⟨OMA.P267356.coreT hT hR h8 z hz, OMA.P267356.coreR hT hR h8 z hz⟩
