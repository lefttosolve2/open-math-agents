import OMAStatements.S_mo_267356
import Mathlib

/-!
With ζ = exp (2πi/8), the constants are ζ^3, ζ^5, ζ^2 and ζ^8 = 1. The hypotheses give
f (u+1) = ζ f u, f (u-1) = ζ⁻¹ f u, f (u/(4u+1)) = ζ f u, f (u/(1-4u)) = ζ⁻¹ f u on the upper
half-plane. Each term of g at z+1 and at z/(4z+1) is moved back to a term of g at z by a short
chain of these steps, written on points a/b; the result is then an identity in ζ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  intro f hT hR z hz
  have h3 : Complex.exp (6 * Real.pi * Complex.I / 8)
      = Complex.exp (2 * Real.pi * Complex.I / 8) ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h5 : Complex.exp (10 * Real.pi * Complex.I / 8)
      = Complex.exp (2 * Real.pi * Complex.I / 8) ^ 5 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : Complex.exp (4 * Real.pi * Complex.I / 8)
      = Complex.exp (2 * Real.pi * Complex.I / 8) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h8 : Complex.exp (2 * Real.pi * Complex.I / 8) ^ 8 = 1 := by
    rw [← Complex.exp_nat_mul,
      show ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I by
        push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have h0 : Complex.exp (2 * Real.pi * Complex.I / 8) ≠ 0 := Complex.exp_ne_zero _
  unfold OMA.S_mo_267356.heckeG
  rw [h3, h5, h2]
  generalize Complex.exp (2 * Real.pi * Complex.I / 8) = ζ at hT hR h8 h0 ⊢
  have hI : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  -- nonvanishing and positivity helpers
  have ne1 : ∀ u : ℂ, 0 < u.im → 4 * u + 1 ≠ 0 := by
    intro u hu h
    have := congrArg Complex.im h
    simp at this
    linarith
  have ne2 : ∀ u : ℂ, 0 < u.im → 1 - 4 * u ≠ 0 := by
    intro u hu h
    have := congrArg Complex.im h
    simp at this
    linarith
  have imR : ∀ u : ℂ, 0 < u.im → 0 < (u / (4 * u + 1)).im := by
    intro u hu
    have hn := Complex.normSq_pos.mpr (ne1 u hu)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hn
    have key : u.im * (4 * u + 1).re - u.re * (4 * u + 1).im = u.im := by simp; ring
    rw [key]; exact hu
  have imRm : ∀ u : ℂ, 0 < u.im → 0 < (u / (1 - 4 * u)).im := by
    intro u hu
    have hn := Complex.normSq_pos.mpr (ne2 u hu)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hn
    have key : u.im * (1 - 4 * u).re - u.re * (1 - 4 * u).im = u.im := by simp; ring
    rw [key]; exact hu
  have Tm : ∀ u : ℂ, 0 < u.im → f (u - 1) = ζ⁻¹ * f u := by
    intro u hu
    have h := hT (u - 1) (by simpa using hu)
    rw [sub_add_cancel] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  have Rm : ∀ u : ℂ, 0 < u.im → f (u / (1 - 4 * u)) = ζ⁻¹ * f u := by
    intro u hu
    have hw := ne2 u hu
    have h := hR (u / (1 - 4 * u)) (imRm u hu)
    have e : u / (1 - 4 * u) / (4 * (u / (1 - 4 * u)) + 1) = u := by
      rw [div_eq_iff (ne1 _ (imRm u hu))]
      linear_combination (div_mul_cancel₀ u hw)
    rw [e] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  -- generic steps on points a / b
  have TpG : ∀ a b c d : ℂ, b ≠ 0 → d ≠ 0 → 0 < (a / b).im → (a + b) * d = c * b →
      f (c / d) = ζ * f (a / b) ∧ 0 < (c / d).im := by
    intro a b c d hb hd hp key
    have e : a / b + 1 = c / d := by
      rw [div_add_one hb, div_eq_div_iff hb hd]; exact key
    rw [← e]
    exact ⟨hT _ hp, by simpa using hp⟩
  have TmG : ∀ a b c d : ℂ, b ≠ 0 → d ≠ 0 → 0 < (a / b).im → (a - b) * d = c * b →
      f (c / d) = ζ⁻¹ * f (a / b) ∧ 0 < (c / d).im := by
    intro a b c d hb hd hp key
    have e : a / b - 1 = c / d := by
      rw [div_sub_one hb, div_eq_div_iff hb hd]; exact key
    rw [← e]
    exact ⟨Tm _ hp, by simpa using hp⟩
  have RpG : ∀ a b c d : ℂ, b ≠ 0 → d ≠ 0 → 0 < (a / b).im → a * d = c * (4 * a + b) →
      f (c / d) = ζ * f (a / b) ∧ 0 < (c / d).im := by
    intro a b c d hb hd hp key
    have e : a / b / (4 * (a / b) + 1) = c / d := by
      rw [div_eq_div_iff (ne1 _ hp) hd]
      linear_combination b⁻¹ * key + c * mul_inv_cancel₀ hb
    rw [← e]
    exact ⟨hR _ hp, imR _ hp⟩
  have RmG : ∀ a b c d : ℂ, b ≠ 0 → d ≠ 0 → 0 < (a / b).im → a * d = c * (b - 4 * a) →
      f (c / d) = ζ⁻¹ * f (a / b) ∧ 0 < (c / d).im := by
    intro a b c d hb hd hp key
    have e : a / b / (1 - 4 * (a / b)) = c / d := by
      rw [div_eq_div_iff (ne2 _ hp) hd]
      linear_combination b⁻¹ * key + c * mul_inv_cancel₀ hb
    rw [← e]
    exact ⟨Rm _ hp, imRm _ hp⟩
  -- denominators
  have d3 : (3 : ℂ) ≠ 0 := by norm_num
  have d1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have dA : 4 * z + 1 ≠ 0 := ne1 z hz
  have dB1 : 4 * z + 3 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have dB2 : 8 * z + 3 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have dB3 : 12 * z + 3 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have dC1 : 4 * z - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have dC2 : 8 * z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have dD : -12 * z - 3 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  -- starting points
  have p0 : 0 < (z / 3).im := by simp; linarith
  have p1 : 0 < ((z + 1) / 3).im := by simp; linarith
  have p2 : 0 < ((z + 2) / 3).im := by simp; linarith
  have p3 : 0 < (3 * z / 1).im := by simp; linarith
  refine ⟨?_, ?_⟩
  · -- z ↦ z + 1
    have q0 : 0 < (3 * z).im := by simp; linarith
    have q1 : 0 < (3 * z + 1).im := by simp; linarith
    have q2 : 0 < (3 * z + 1 + 1).im := by simp; linarith
    rw [show 3 * (z + 1) = 3 * z + 1 + 1 + 1 by ring, hT _ q2, hT _ q1, hT _ q0,
      show (z + 1 + 1) / 3 = (z + 2) / 3 by ring, show (z + 1 + 2) / 3 = z / 3 + 1 by ring,
      hT _ p0]
    linear_combination (-f ((z + 1) / 3)) * h8
  · -- z ↦ z / (4 z + 1)
    -- Term A
    obtain ⟨a1, pa1⟩ := RmG (z + 1) 3 (-(z + 1)) (4 * z + 1) d3 dA p1 (by ring)
    obtain ⟨a2, -⟩ := TpG (-(z + 1)) (4 * z + 1) (3 * z) (4 * z + 1) dA dA pa1 (by ring)
    -- Term B
    obtain ⟨b1, pb1⟩ := RpG z 3 z (4 * z + 3) d3 dB1 p0 (by ring)
    obtain ⟨b2, pb2⟩ := RpG z (4 * z + 3) z (8 * z + 3) dB1 dB2 pb1 (by ring)
    obtain ⟨b3, -⟩ := RpG z (8 * z + 3) z (12 * z + 3) dB2 dB3 pb2 (by ring)
    -- Term C
    obtain ⟨c1, pc1⟩ := TmG (z + 2) 3 (z - 1) 3 d3 d3 p2 (by ring)
    obtain ⟨c2, pc2⟩ := RpG (z - 1) 3 (z - 1) (4 * z - 1) d3 dC1 pc1 (by ring)
    obtain ⟨c3, pc3⟩ := TmG (z - 1) (4 * z - 1) (-3 * z) (4 * z - 1) dC1 dC1 pc2 (by ring)
    obtain ⟨c4, pc4⟩ := RpG (-3 * z) (4 * z - 1) (3 * z) (8 * z + 1) dC1 dC2 pc3 (by ring)
    obtain ⟨c5, pc5⟩ := TmG (3 * z) (8 * z + 1) (-5 * z - 1) (8 * z + 1) dC2 dC2 pc4 (by ring)
    obtain ⟨c6, -⟩ := RpG (-5 * z - 1) (8 * z + 1) (5 * z + 1) (12 * z + 3) dC2 dB3 pc5
      (by ring)
    -- Term D
    obtain ⟨e1, pe1⟩ := TpG (3 * z) 1 (3 * z + 1) 1 d1 d1 p3 (by ring)
    obtain ⟨e2, pe2⟩ := RmG (3 * z + 1) 1 (3 * z + 1) (-12 * z - 3) d1 dD pe1 (by ring)
    obtain ⟨e3, -⟩ := TpG (3 * z + 1) (-12 * z - 3) (9 * z + 2) (12 * z + 3) dD dB3 pe2
      (by ring)
    simp only [div_one] at e1 e2
    have hA : 3 * (z / (4 * z + 1)) = 3 * z / (4 * z + 1) := by
      rw [eq_div_iff dA]
      linear_combination (3 * z) * mul_inv_cancel₀ dA
    have hB : z / (4 * z + 1) / 3 = z / (12 * z + 3) := by
      rw [eq_div_iff dB3]
      linear_combination z * mul_inv_cancel₀ dA
    have hC : (z / (4 * z + 1) + 1) / 3 = (5 * z + 1) / (12 * z + 3) := by
      rw [eq_div_iff dB3]
      linear_combination z * mul_inv_cancel₀ dA
    have hD : (z / (4 * z + 1) + 2) / 3 = (9 * z + 2) / (12 * z + 3) := by
      rw [eq_div_iff dB3]
      linear_combination z * mul_inv_cancel₀ dA
    rw [hA, hB, hC, hD, a2, a1, b3, b2, b1, c6, c5, c4, c3, c2, c1, e3, e2, e1]
    linear_combination (f ((z + 1) / 3) + ζ ^ 5 * f ((z + 2) / 3) *
        ((ζ * ζ⁻¹) ^ 2 + ζ * ζ⁻¹ + 1) + ζ ^ 3 * f (3 * z)) * hI - f ((z + 1) / 3) * h8
