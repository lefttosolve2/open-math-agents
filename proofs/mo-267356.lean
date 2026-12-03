import OMAStatements.S_mo_267356
import Mathlib

namespace Mo267356

open OMA.S_mo_267356

noncomputable def zt : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

theorem zt_ne : zt ≠ 0 := Complex.exp_ne_zero _

theorem zt8 : zt ^ 8 = 1 := by
  unfold zt
  rw [← Complex.exp_nat_mul]
  have h : ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 8) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem e5 : Complex.exp (10 * Real.pi * Complex.I / 8) = zt ^ 5 := by
  unfold zt
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e2 : Complex.exp (4 * Real.pi * Complex.I / 8) = zt ^ 2 := by
  unfold zt
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e3 : Complex.exp (6 * Real.pi * Complex.I / 8) = zt ^ 3 := by
  unfold zt
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem imS (u : ℂ) (hu : 0 < u.im) : 4 * u + 1 ≠ 0 ∧ 0 < (u / (4 * u + 1)).im := by
  have hre : (4 * u + 1).re = 4 * u.re + 1 := by simp
  have him : (4 * u + 1).im = 4 * u.im := by simp
  have hne : 4 * u + 1 ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    rw [him] at h2
    simp at h2
    linarith
  refine ⟨hne, ?_⟩
  have hn : 0 < Complex.normSq (4 * u + 1) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im, hre, him]
  have e : u.im * (4 * u.re + 1) / Complex.normSq (4 * u + 1)
      - u.re * (4 * u.im) / Complex.normSq (4 * u + 1) = u.im / Complex.normSq (4 * u + 1) := by
    ring
  rw [e]
  exact div_pos hu hn

theorem imSinv (u : ℂ) (hu : 0 < u.im) : 1 - 4 * u ≠ 0 ∧ 0 < (u / (1 - 4 * u)).im := by
  have hre : (1 - 4 * u).re = 1 - 4 * u.re := by simp
  have him : (1 - 4 * u).im = -(4 * u.im) := by simp
  have hne : 1 - 4 * u ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    rw [him] at h2
    simp at h2
    linarith
  refine ⟨hne, ?_⟩
  have hn : 0 < Complex.normSq (1 - 4 * u) := Complex.normSq_pos.mpr hne
  rw [Complex.div_im, hre, him]
  have e : u.im * (1 - 4 * u.re) / Complex.normSq (1 - 4 * u)
      - u.re * (-(4 * u.im)) / Complex.normSq (1 - 4 * u) = u.im / Complex.normSq (1 - 4 * u) := by
    ring
  rw [e]
  exact div_pos hu hn

theorem main' (f : ℂ → ℂ)
    (H1 : ∀ z : ℂ, 0 < z.im → f (z + 1) = zt * f z)
    (H2 : ∀ z : ℂ, 0 < z.im → f (z / (4 * z + 1)) = zt * f z)
    (z : ℂ) (hz : 0 < z.im) :
    heckeG f (z + 1) = Complex.exp (6 * Real.pi * Complex.I / 8) * heckeG f z ∧
    heckeG f (z / (4 * z + 1)) = Complex.exp (6 * Real.pi * Complex.I / 8) * heckeG f z := by
  have h41 : 4 * z + 1 ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have h43 : 4 * z + 3 ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have h83 : 8 * z + 3 ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have h81 : 8 * z + 1 ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have h4m : 4 * z - 1 ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have h41' : z * 4 + 1 ≠ 0 := by rwa [mul_comm]
  have h43' : z * 4 + 3 ≠ 0 := by rwa [mul_comm]
  have h83' : z * 8 + 3 ≠ 0 := by rwa [mul_comm]
  have h81' : z * 8 + 1 ≠ 0 := by rwa [mul_comm]
  have h4m' : z * 4 - 1 ≠ 0 := by rwa [mul_comm]
  have i3z : 0 < (3 * z).im := by
    have : (3 * z).im = 3 * z.im := by simp
    rw [this]
    linarith
  have i3z1 : 0 < (3 * z + 1).im := by
    have : (3 * z + 1).im = 3 * z.im := by simp
    rw [this]
    linarith
  have i3z2 : 0 < (3 * z + 1 + 1).im := by
    have : (3 * z + 1 + 1).im = 3 * z.im := by simp
    rw [this]
    linarith
  have iz3 : 0 < (z / 3).im := by
    have : (z / 3).im = z.im / 3 := by simp
    rw [this]
    exact div_pos hz (by norm_num)
  have iz13 : 0 < ((z + 1) / 3).im := by
    have : ((z + 1) / 3).im = z.im / 3 := by simp
    rw [this]
    exact div_pos hz (by norm_num)
  have iz23 : 0 < ((z + 2) / 3).im := by
    have : ((z + 2) / 3).im = z.im / 3 := by simp
    rw [this]
    exact div_pos hz (by norm_num)
  have D1 : ∀ u : ℂ, 0 < u.im → f (u - 1) = zt⁻¹ * f u := by
    intro u hu
    have h := H1 (u - 1) (by simpa using hu)
    rw [sub_add_cancel] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ zt_ne, one_mul]
  have D2 : ∀ u : ℂ, 0 < u.im → f (u / (1 - 4 * u)) = zt⁻¹ * f u := by
    intro u hu
    obtain ⟨hne, him⟩ := imSinv u hu
    have hne' : 1 - u * 4 ≠ 0 := by rwa [mul_comm]
    have h := H2 _ him
    have e1 : 4 * (u / (1 - 4 * u)) + 1 = 1 / (1 - 4 * u) := by
      field_simp
      ring
    have e : u / (1 - 4 * u) / (4 * (u / (1 - 4 * u)) + 1) = u := by
      rw [e1]
      field_simp
    rw [e] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ zt_ne, one_mul]
  have Rstep : ∀ w : ℂ, 0 < w.im →
      f ((w - 1) / (4 * (w - 1) + 1)) = f w ∧ 0 < ((w - 1) / (4 * (w - 1) + 1)).im := by
    intro w hw
    have hw1 : 0 < (w - 1).im := by simpa using hw
    obtain ⟨_, him⟩ := imS _ hw1
    refine ⟨?_, him⟩
    rw [H2 _ hw1, D1 w hw, ← mul_assoc, mul_inv_cancel₀ zt_ne, one_mul]
  have T1 : f (3 * (z / (4 * z + 1))) = f ((z + 1) / 3) := by
    obtain ⟨hne, him⟩ := imSinv _ iz13
    have h1 := H1 _ him
    have h2 := D2 _ iz13
    have e : 3 * (z / (4 * z + 1)) = (z + 1) / 3 / (1 - 4 * ((z + 1) / 3)) + 1 := by
      have e1 : 1 - 4 * ((z + 1) / 3) = -(4 * z + 1) / 3 := by ring
      rw [e1]
      field_simp
      ring
    rw [e, h1, h2, ← mul_assoc, mul_inv_cancel₀ zt_ne, one_mul]
  have T2 : f (z / (4 * z + 1) / 3) = zt ^ 3 * f (z / 3) := by
    obtain ⟨n0, i1⟩ := imS _ iz3
    have c1 : z / 3 / (4 * (z / 3) + 1) = z / (4 * z + 3) := by
      have e1 : 4 * (z / 3) + 1 = (4 * z + 3) / 3 := by ring
      rw [e1]
      field_simp
    rw [c1] at i1
    obtain ⟨n1, i2⟩ := imS _ i1
    have c2 : z / (4 * z + 3) / (4 * (z / (4 * z + 3)) + 1) = z / (8 * z + 3) := by
      have e1 : 4 * (z / (4 * z + 3)) + 1 = (8 * z + 3) / (4 * z + 3) := by
        field_simp
        ring
      rw [e1]
      field_simp
    rw [c2] at i2
    have c3 : z / (8 * z + 3) / (4 * (z / (8 * z + 3)) + 1) = z / (4 * z + 1) / 3 := by
      have e1 : 4 * (z / (8 * z + 3)) + 1 = 3 * (4 * z + 1) / (8 * z + 3) := by
        field_simp
        ring
      rw [e1]
      field_simp
    have a1 := H2 _ iz3
    have a2 := H2 _ i1
    have a3 := H2 _ i2
    rw [c1] at a1
    rw [c2] at a2
    rw [c3] at a3
    rw [a3, a2, a1]
    ring
  have T3 : f ((z / (4 * z + 1) + 1) / 3) = f ((z + 2) / 3) := by
    obtain ⟨a1, i1⟩ := Rstep _ iz23
    have c1 : ((z + 2) / 3 - 1) / (4 * ((z + 2) / 3 - 1) + 1) = (z - 1) / (4 * z - 1) := by
      have e1 : (z + 2) / 3 - 1 = (z - 1) / 3 := by ring
      have e2 : 4 * ((z - 1) / 3) + 1 = (4 * z - 1) / 3 := by ring
      rw [e1, e2]
      field_simp
    rw [c1] at a1 i1
    obtain ⟨a2, i2⟩ := Rstep _ i1
    have c2 : ((z - 1) / (4 * z - 1) - 1) / (4 * ((z - 1) / (4 * z - 1) - 1) + 1)
        = 3 * z / (8 * z + 1) := by
      have e1 : (z - 1) / (4 * z - 1) - 1 = -(3 * z) / (4 * z - 1) := by
        field_simp
        ring
      have e2 : 4 * (-(3 * z) / (4 * z - 1)) + 1 = -(8 * z + 1) / (4 * z - 1) := by
        field_simp
        ring
      rw [e1, e2]
      field_simp
    rw [c2] at a2 i2
    obtain ⟨a3, -⟩ := Rstep _ i2
    have c3 : (3 * z / (8 * z + 1) - 1) / (4 * (3 * z / (8 * z + 1) - 1) + 1)
        = (z / (4 * z + 1) + 1) / 3 := by
      have e1 : 3 * z / (8 * z + 1) - 1 = -(5 * z + 1) / (8 * z + 1) := by
        field_simp
        ring
      have e2 : 4 * (-(5 * z + 1) / (8 * z + 1)) + 1 = -(3 * (4 * z + 1)) / (8 * z + 1) := by
        field_simp
        ring
      have e3 : (z / (4 * z + 1) + 1) / 3 = (5 * z + 1) / (3 * (4 * z + 1)) := by
        field_simp
        ring
      rw [e1, e2, e3]
      field_simp
    rw [c3] at a3
    rw [a3, a2, a1]
  have T4 : f ((z / (4 * z + 1) + 2) / 3) = zt * f (3 * z) := by
    obtain ⟨hne, him⟩ := imSinv _ i3z1
    have b1 := H1 _ him
    have b2 := D2 _ i3z1
    have b3 := H1 _ i3z
    have e : (z / (4 * z + 1) + 2) / 3 = (3 * z + 1) / (1 - 4 * (3 * z + 1)) + 1 := by
      have e1 : 1 - 4 * (3 * z + 1) = -(3 * (4 * z + 1)) := by ring
      rw [e1]
      field_simp
      ring
    rw [e, b1, b2, b3, ← mul_assoc, mul_inv_cancel₀ zt_ne, one_mul]
  have U1 : f (3 * (z + 1)) = zt ^ 3 * f (3 * z) := by
    have e : 3 * (z + 1) = 3 * z + 1 + 1 + 1 := by ring
    rw [e, H1 _ i3z2, H1 _ i3z1, H1 _ i3z]
    ring
  have U2 : (z + 1 + 1) / 3 = (z + 2) / 3 := by ring
  have U3 : f ((z + 1 + 2) / 3) = zt * f (z / 3) := by
    have e : (z + 1 + 2) / 3 = z / 3 + 1 := by ring
    rw [e, H1 _ iz3]
  constructor
  · show f (3 * (z + 1)) + f ((z + 1) / 3)
        + Complex.exp (10 * Real.pi * Complex.I / 8) * f ((z + 1 + 1) / 3)
        + Complex.exp (4 * Real.pi * Complex.I / 8) * f ((z + 1 + 2) / 3)
      = Complex.exp (6 * Real.pi * Complex.I / 8) * (f (3 * z) + f (z / 3)
        + Complex.exp (10 * Real.pi * Complex.I / 8) * f ((z + 1) / 3)
        + Complex.exp (4 * Real.pi * Complex.I / 8) * f ((z + 2) / 3))
    rw [U1, U2, U3, e5, e2, e3]
    linear_combination (-(f ((z + 1) / 3))) * zt8
  · show f (3 * (z / (4 * z + 1))) + f (z / (4 * z + 1) / 3)
        + Complex.exp (10 * Real.pi * Complex.I / 8) * f ((z / (4 * z + 1) + 1) / 3)
        + Complex.exp (4 * Real.pi * Complex.I / 8) * f ((z / (4 * z + 1) + 2) / 3)
      = Complex.exp (6 * Real.pi * Complex.I / 8) * (f (3 * z) + f (z / 3)
        + Complex.exp (10 * Real.pi * Complex.I / 8) * f ((z + 1) / 3)
        + Complex.exp (4 * Real.pi * Complex.I / 8) * f ((z + 2) / 3))
    rw [T1, T2, T3, T4, e5, e2, e3]
    linear_combination (-(f ((z + 1) / 3))) * zt8

end Mo267356

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := fun f H1 H2 z hz => Mo267356.main' f H1 H2 z hz
