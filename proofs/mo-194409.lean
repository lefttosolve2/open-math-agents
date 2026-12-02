import OMAStatements.S_mo_194409
import Mathlib

open Complex
open scoped ComplexConjugate
private theorem seven (w : ℂ) (hw : w ^ 7 = 1) :
    ∃ n : ℕ, ‖w ^ 3 + w + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h : w = 1
  · refine ⟨9, ?_⟩
    subst w
    norm_num
  · have hgeom : 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 = 0 := by
      have hf :
          (w-1)*(1+w+w^2+w^3+w^4+w^5+w^6) = 0 := by
        calc
          _ = w^7-1 := by ring
          _ = 0 := by rw [hw]; ring
      exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h)
    have hunit : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
    have hwconj : conj w = w^6 := by
      have hmul : w * conj w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
        norm_num
      have hw7 : w*w^6 = 1 := by
        calc
          w*w^6 = w^7 := by ring
          _ = 1 := hw
      have hnz : w ≠ 0 := by
        intro hz
        rw [hz] at hw
        norm_num at hw
      apply (mul_left_cancel₀ hnz)
      exact hmul.trans hw7.symm
    have hw18 : (w^6)^3 = w^4 := by
      calc
        (w^6)^3 = (w^7)^2 * w^4 := by ring
        _ = w^4 := by rw [hw]; ring
    have hPconj : conj (w^3+w+1) = w^4+w^6+1 := by
      simp only [map_add, map_pow, map_one, hwconj, hw18]
    have hP : (w^3+w+1)*(w^4+w^6+1) = (2:ℂ) := by
      calc
        _ = 2+(1+w+w^2+w^3+w^4+w^5+w^6) +
            (w^7-1)*(2+w^2) := by ring
        _ = 2 := by rw [hgeom,hw]; ring
    refine ⟨2, ?_⟩
    apply Complex.ofReal_injective
    calc
      (((‖w^3+w+1‖^2 : ℝ) : ℂ)) =
         (w^3+w+1)*conj (w^3+w+1) := by simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (w^3+w+1)).symm
      _ = (2:ℂ) := by rw [hPconj]; exact hP

private theorem thirteen (w : ℂ) (hw : w ^ 13 = 1) :
    ∃ n : ℕ, ‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 = (n : ℝ) := by
  by_cases h : w = 1
  · refine ⟨16, ?_⟩
    subst w
    norm_num
  · have hgeom : 1 + w + w^2 + w^3 + w^4 + w^5 + w^6 + w^7 + w^8 + w^9 + w^10 + w^11 + w^12 = 0 := by
      have hf :
          (w-1)*(1+w+w^2+w^3+w^4+w^5+w^6+w^7+w^8+w^9+w^10+w^11+w^12) = 0 := by
        calc
          _ = w^13-1 := by ring
          _ = 0 := by rw [hw]; ring
      exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h)
    have hunit : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw (by decide)
    have hwconj : conj w = w^12 := by
      have hmul : w * conj w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
        norm_num
      have hw13 : w*w^12 = 1 := by
        calc
          w*w^12 = w^13 := by ring
          _ = 1 := hw
      have hnz : w ≠ 0 := by
        intro hz
        rw [hz] at hw
        norm_num at hw
      apply (mul_left_cancel₀ hnz)
      exact hmul.trans hw13.symm
    have hw72 : (w^12)^6 = w^7 := by
      calc
        (w^12)^6 = (w^13)^5 * w^7 := by ring
        _ = w^7 := by rw [hw]; ring
    have hw60 : (w^12)^5 = w^8 := by
      calc
        (w^12)^5 = (w^13)^4 * w^8 := by ring
        _ = w^8 := by rw [hw]; ring
    have hw24 : (w^12)^2 = w^11 := by
      calc
        (w^12)^2 = w^13 * w^11 := by ring
        _ = w^11 := by rw [hw]; ring
    have hPconj : conj (w^6+w^5+w^2+1) = w^7+w^8+w^11+1 := by
      simp only [map_add, map_pow, map_one, hwconj, hw72, hw60, hw24]
    have hP : (w^6+w^5+w^2+1)*(w^7+w^8+w^11+1) = (3:ℂ) := by
      calc
        _ = 3+(1+w+w^2+w^3+w^4+w^5+w^6+w^7+w^8+w^9+w^10+w^11+w^12) +
            (w^13-1)*(3+w+w^3+w^4) := by ring
        _ = 3 := by rw [hgeom,hw]; ring
    refine ⟨3, ?_⟩
    apply Complex.ofReal_injective
    calc
      (((‖w^6+w^5+w^2+1‖^2 : ℝ) : ℂ)) =
         (w^6+w^5+w^2+1)*conj (w^6+w^5+w^2+1) := by
          simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (w^6+w^5+w^2+1)).symm
      _ = (3:ℂ) := by rw [hPconj]; exact hP


theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  exact ⟨seven, thirteen⟩
