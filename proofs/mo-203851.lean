import OMAStatements.S_mo_203851
import Mathlib

open OMA.S_mo_203851 Complex

namespace OMA.Am59d

lemma two_pi_cpow (s : ℂ) : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
  have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (-s)
  simpa using this

end OMA.Am59d

theorem OMA.solution : type_of% @OMA.S_mo_203851.main := by
  intro s hs hs1 hz hw hc
  have hs' : s ≠ 1 := by simpa using hs1 0
  have hA := riemannZeta_one_sub hs hs'
  have hG : Gamma s ≠ 0 := Gamma_ne_zero hs
  have hG' : Gamma (1 - s) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    apply hs1 n
    linear_combination -h
  have hB := Gamma_mul_Gamma_one_sub s
  have hsin2 : Complex.sin ((Real.pi : ℂ) * s) = 2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) := by
    rw [← Complex.sin_two_mul]; ring_nf
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsn : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro h0
    rw [hsin2, h0] at hB
    simp at hB
    rcases hB with h | h
    · exact hG h
    · exact hG' h
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have ha : (2 : ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have hb : (Real.pi : ℂ) ^ s ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; simp [hpi]
  have e1 : (2 * (Real.pi : ℂ)) ^ (-s) = ((2 : ℂ) ^ s)⁻¹ * ((Real.pi : ℂ) ^ s)⁻¹ := by
    rw [OMA.Am59d.two_pi_cpow, Complex.cpow_neg, Complex.cpow_neg]
  have e2 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ s / (2 * (Real.pi : ℂ)) := by
    have h : -(1 - s) = s - 1 := by ring
    rw [h, Complex.cpow_sub _ _ h2π, Complex.cpow_one]
    have h' := OMA.Am59d.two_pi_cpow (-s)
    rw [neg_neg] at h'
    rw [h']
  have e3 : (2 : ℂ) ^ (1 - s) = 2 / (2 : ℂ) ^ s := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  have e4 : (Real.pi : ℂ) ^ (s - 1) = (Real.pi : ℂ) ^ s / (Real.pi : ℂ) := by
    rw [Complex.cpow_sub _ _ hpi, Complex.cpow_one]
  have e5 : (Real.pi : ℂ) ^ (-s) = ((Real.pi : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  rw [e1] at hA
  have hP : Gamma s * Gamma (1 - s) * (2 * Complex.sin ((Real.pi : ℂ) * s / 2) *
      Complex.cos ((Real.pi : ℂ) * s / 2)) = Real.pi := by
    rw [hsin2] at hB
    rw [eq_div_iff (by simp [hsn, hc])] at hB
    exact hB
  unfold Psi
  rw [e1, e2, e3, e4, e5, Complex.tan_eq_sin_div_cos, hA]
  generalize (2 : ℂ) ^ s = a at *
  generalize (Real.pi : ℂ) ^ s = b at *
  generalize Complex.sin ((Real.pi : ℂ) * s / 2) = sn at *
  generalize Complex.cos ((Real.pi : ℂ) * s / 2) = c at *
  generalize Gamma (1 - s) = G' at *
  generalize Gamma s = G at *
  generalize riemannZeta s = z at *
  have hG'eq : G' = Real.pi / (G * (2 * sn * c)) := by
    rw [eq_div_iff (by simp [hG, hsn, hc])]
    linear_combination hP
  subst hG'eq
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
