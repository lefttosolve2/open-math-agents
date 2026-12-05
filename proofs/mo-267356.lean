import OMAStatements.S_mo_267356

namespace OMA.P_mo_267356

open OMA.S_mo_267356

theorem im_div_pos (a b : ℂ) (hb : b ≠ 0) (h : 0 < a.im * b.re - a.re * b.im) :
    0 < (a / b).im := by
  rw [Complex.div_im, ← sub_div]
  exact div_pos h (Complex.normSq_pos.mpr hb)

theorem ne_of_im_pos {b : ℂ} (h : 0 < b.im) : b ≠ 0 := by
  rintro rfl
  simp at h

theorem ne_of_im_neg {b : ℂ} (h : b.im < 0) : b ≠ 0 := by
  rintro rfl
  simp at h

theorem stepT (f : ℂ → ℂ) (q : ℂ) (hT : ∀ z : ℂ, 0 < z.im → f (z + 1) = q * f z)
    (a b : ℂ) (hb : b ≠ 0) (him : 0 < (a / b).im) :
    f ((a + b) / b) = q * f (a / b) := by
  rw [← div_add_one hb]
  exact hT _ him

theorem stepR (f : ℂ → ℂ) (q : ℂ)
    (hR : ∀ z : ℂ, 0 < z.im → f (z / (4 * z + 1)) = q * f z)
    (a b : ℂ) (hb : b ≠ 0) (him : 0 < (a / b).im) :
    f (a / (4 * a + b)) = q * f (a / b) := by
  have e : a / b / (4 * (a / b) + 1) = a / (4 * a + b) := by
    field_simp
  rw [← e]
  exact hR _ him

theorem main_proof (f : ℂ → ℂ)
    (hT : ∀ z : ℂ, 0 < z.im → f (z + 1) = Complex.exp (2 * Real.pi * Complex.I / 8) * f z)
    (hR : ∀ z : ℂ, 0 < z.im →
      f (z / (4 * z + 1)) = Complex.exp (2 * Real.pi * Complex.I / 8) * f z)
    (z : ℂ) (hz : 0 < z.im) :
    heckeG f (z + 1) = Complex.exp (6 * Real.pi * Complex.I / 8) * heckeG f z ∧
      heckeG f (z / (4 * z + 1)) = Complex.exp (6 * Real.pi * Complex.I / 8) * heckeG f z := by
  set q := Complex.exp (2 * Real.pi * Complex.I / 8) with hq
  have h8 : q ^ 8 = 1 := by
    rw [hq, ← Complex.exp_nat_mul]
    rw [show ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I by
      push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have e6 : Complex.exp (6 * Real.pi * Complex.I / 8) = q ^ 3 := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e10 : Complex.exp (10 * Real.pi * Complex.I / 8) = q ^ 5 := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e4 : Complex.exp (4 * Real.pi * Complex.I / 8) = q ^ 2 := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold heckeG
  rw [e6, e10, e4]
  have hz3 : 0 < (3 * z).im := by simp; linarith
  constructor
  · have hA1 := hT (3 * z) hz3
    have hA2 := hT (3 * z + 1) (by simp; linarith)
    have hA3 := hT (3 * z + 1 + 1) (by simp; linarith)
    have hC := hT (z / 3) (by simp; linarith)
    rw [show 3 * (z + 1) = 3 * z + 1 + 1 + 1 by ring, show (z + 1 + 1) / 3 = (z + 2) / 3 by ring,
      show (z + 1 + 2) / 3 = z / 3 + 1 by ring, hA3, hA2, hA1, hC]
    linear_combination (-f ((z + 1) / 3)) * h8
  · have h41 : 4 * z + 1 ≠ 0 := ne_of_im_pos (by simp; linarith)
    have h1 : f (3 * (z / (4 * z + 1))) = f ((z + 1) / 3) := by
      have hv : 0 < ((-z - 1) / (4 * z + 1)).im :=
        im_div_pos _ _ h41 (by simp; ring_nf; linarith)
      have s1 := stepT f q hT (-z - 1) (4 * z + 1) h41 hv
      have s2 := stepR f q hR (-z - 1) (4 * z + 1) h41 hv
      rw [show 3 * (z / (4 * z + 1)) = (-z - 1 + (4 * z + 1)) / (4 * z + 1) by ring, s1, ← s2,
        show 4 * (-z - 1) + (4 * z + 1) = -3 by ring]
      congr 1
      ring
    have h2 : f (z / (4 * z + 1) / 3) = q ^ 3 * f (z / 3) := by
      have h43 : 4 * z + 3 ≠ 0 := ne_of_im_pos (by simp; linarith)
      have h83 : 4 * z + (4 * z + 3) ≠ 0 := ne_of_im_pos (by simp; linarith)
      have t1 := stepR f q hR z 3 (by norm_num) (by simp; linarith)
      have t2 := stepR f q hR z (4 * z + 3) h43
        (im_div_pos _ _ h43 (by simp; ring_nf; linarith))
      have t3 := stepR f q hR z (4 * z + (4 * z + 3)) h83
        (im_div_pos _ _ h83 (by simp; ring_nf; linarith))
      rw [div_div, show (4 * z + 1) * 3 = 4 * z + (4 * z + (4 * z + 3)) by ring, t3, t2, t1]
      ring
    have h3 : f ((z / (4 * z + 1) + 1) / 3) = f ((z + 2) / 3) := by
      have h4m1 : 4 * z - 1 ≠ 0 := ne_of_im_pos (by simp; linarith)
      have hb5 : -8 * z - 1 ≠ 0 := ne_of_im_neg (by simp; linarith)
      have him1 : 0 < ((z - 1) / 3).im := by simp; linarith
      have him3 : 0 < ((-3 * z) / (4 * z - 1)).im :=
        im_div_pos _ _ h4m1 (by simp; ring_nf; linarith)
      have him5 : 0 < ((5 * z + 1) / (-8 * z - 1)).im :=
        im_div_pos _ _ hb5 (by simp; ring_nf; linarith)
      have u1 := stepT f q hT (z - 1) 3 (by norm_num) him1
      have u2 := stepR f q hR (z - 1) 3 (by norm_num) him1
      have u3 := stepT f q hT (-3 * z) (4 * z - 1) h4m1 him3
      have u4 := stepR f q hR (-3 * z) (4 * z - 1) h4m1 him3
      have u5 := stepT f q hT (5 * z + 1) (-8 * z - 1) hb5 him5
      have u6 := stepR f q hR (5 * z + 1) (-8 * z - 1) hb5 him5
      have E1 : (z / (4 * z + 1) + 1) / 3 = (5 * z + 1) / (4 * (5 * z + 1) + (-8 * z - 1)) := by
        rw [div_add_one h41, div_div]
        congr 1 <;> ring
      have E2 : (5 * z + 1 + (-8 * z - 1)) / (-8 * z - 1) =
          (-3 * z) / (4 * (-3 * z) + (4 * z - 1)) := by
        congr 1 <;> ring
      have E3 : (-3 * z + (4 * z - 1)) / (4 * z - 1) = (z - 1) / (4 * (z - 1) + 3) := by
        congr 1 <;> ring
      have E4 : (z - 1 + 3) / 3 = (z + 2) / 3 := by
        congr 1
        ring
      rw [E1, u6, ← u5, E2, u4, ← u3, E3, u2, ← u1, E4]
    have h4 : f ((z / (4 * z + 1) + 2) / 3) = q * f (3 * z) := by
      have hb12 : 12 * z + 3 ≠ 0 := ne_of_im_pos (by simp; linarith)
      have himq : 0 < ((-3 * z - 1) / (12 * z + 3)).im :=
        im_div_pos _ _ hb12 (by simp; ring_nf; linarith)
      have v1 := hT (3 * z) hz3
      have v2 := stepR f q hR (-3 * z - 1) (12 * z + 3) hb12 himq
      have v3 := stepT f q hT (-3 * z - 1) (12 * z + 3) hb12 himq
      have E5 : (z / (4 * z + 1) + 2) / 3 = (-3 * z - 1 + (12 * z + 3)) / (12 * z + 3) := by
        rw [div_add' _ _ _ h41, div_div]
        congr 1 <;> ring
      have E6 : (-3 * z - 1) / (4 * (-3 * z - 1) + (12 * z + 3)) = 3 * z + 1 := by
        rw [show 4 * (-3 * z - 1) + (12 * z + 3) = -1 by ring, div_neg, div_one]
        ring
      rw [E5, v3, ← v2, E6, v1]
    rw [h1, h2, h3, h4]
    linear_combination (-f ((z + 1) / 3)) * h8

end OMA.P_mo_267356

theorem OMA.solution : type_of% @OMA.S_mo_267356.main :=
  fun f hT hR z hz => OMA.P_mo_267356.main_proof f hT hR z hz
