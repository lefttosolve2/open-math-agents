import OMAStatements.S_mo_194409
import Mathlib

/-!
# Integrality of `|p(w)|^2` at roots of unity (MathOverflow 194409)

For `w^7 = 1`: if `w = 1`, `‖w^3 + w + 1‖^2 = 9`; if `w ≠ 1`, `1 + w + ... + w^6 = 0` and
`(w^3 + w + 1) * star (w^3 + w + 1) = 2 + ∑_{k=0}^6 w^k = 2`.
For `w^13 = 1`: if `w = 1`, `‖w^6 + w^5 + w^2 + 1‖^2 = 16`; if `w ≠ 1`,
`(w^6 + w^5 + w^2 + 1) * star (w^6 + w^5 + w^2 + 1) = 3 + ∑_{k=0}^{12} w^k = 3`.
-/

private lemma star_of_norm_one {w : ℂ} (h : ‖w‖ = 1) : star w = w⁻¹ := by
  have hmul : w * star w = 1 := by
    change w * starRingEnd ℂ w = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  refine ⟨?_, ?_⟩
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      refine ⟨9, ?_⟩
      norm_num
    · have hnorm : ‖w‖ = 1 := by
        have hpow : ‖w‖ ^ 7 = 1 := by rw [← norm_pow, hw, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).mp hpow
      have hstar : star w = w⁻¹ := star_of_norm_one hnorm
      have hw0 : w ≠ 0 := fun h => by rw [h] at hw; norm_num at hw
      have hgeom : (∑ i ∈ Finset.range 7, w ^ i) = 0 := by
        have hmul : (w - 1) * ∑ i ∈ Finset.range 7, w ^ i = 0 := by
          rw [mul_geom_sum, hw, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw1)
      have hsum7 : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 = 0 := by
        simpa [Finset.sum_range_succ, add_assoc] using hgeom
      have hconj : (w ^ 3 + w + 1) * star (w ^ 3 + w + 1) = (2 : ℂ) := by
        change (w ^ 3 + w + 1) * starRingEnd ℂ (w ^ 3 + w + 1) = 2
        simp only [map_add, map_pow, map_one]
        change (w ^ 3 + w + 1) * ((star w) ^ 3 + star w + 1) = 2
        rw [hstar]
        have hinv : w⁻¹ = w ^ 6 := by
          apply mul_left_cancel₀ hw0
          calc w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
            _ = w ^ 7 := hw.symm
            _ = w * w ^ 6 := by ring
        have h18 : (w ^ 6) ^ 3 = w ^ 4 := by
          calc (w ^ 6) ^ 3 = (w ^ 7) ^ 2 * w ^ 4 := by ring
            _ = w ^ 4 := by rw [hw]; ring
        rw [hinv, h18]
        calc (w ^ 3 + w + 1) * (w ^ 4 + w ^ 6 + 1)
            = 2 + (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6) +
              (w ^ 7 - 1) * (w ^ 2 + 2) := by ring
          _ = 2 := by rw [hsum7, hw]; ring
      refine ⟨2, ?_⟩
      have hsq : ((‖w ^ 3 + w + 1‖ ^ 2 : ℝ) : ℂ) =
          (w ^ 3 + w + 1) * star (w ^ 3 + w + 1) := by
        change _ = (w ^ 3 + w + 1) * starRingEnd ℂ (w ^ 3 + w + 1)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj] at hsq
      exact_mod_cast hsq
  · intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      refine ⟨16, ?_⟩
      norm_num
    · have hnorm : ‖w‖ = 1 := by
        have hpow : ‖w‖ ^ 13 = 1 := by rw [← norm_pow, hw, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).mp hpow
      have hstar : star w = w⁻¹ := star_of_norm_one hnorm
      have hw0 : w ≠ 0 := fun h => by rw [h] at hw; norm_num at hw
      have hgeom : (∑ i ∈ Finset.range 13, w ^ i) = 0 := by
        have hmul : (w - 1) * ∑ i ∈ Finset.range 13, w ^ i = 0 := by
          rw [mul_geom_sum, hw, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw1)
      have hsum13 : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 +
          w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12 = 0 := by
        simpa [Finset.sum_range_succ, add_assoc] using hgeom
      have hconj : (w ^ 6 + w ^ 5 + w ^ 2 + 1) * star (w ^ 6 + w ^ 5 + w ^ 2 + 1) = (3 : ℂ) := by
        change (w ^ 6 + w ^ 5 + w ^ 2 + 1) * starRingEnd ℂ (w ^ 6 + w ^ 5 + w ^ 2 + 1) = 3
        simp only [map_add, map_pow, map_one]
        change (w ^ 6 + w ^ 5 + w ^ 2 + 1) * ((star w) ^ 6 + (star w) ^ 5 + (star w) ^ 2 + 1) = 3
        rw [hstar]
        have hinv : w⁻¹ = w ^ 12 := by
          apply mul_left_cancel₀ hw0
          calc w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
            _ = w ^ 13 := hw.symm
            _ = w * w ^ 12 := by ring
        have h72 : (w ^ 12) ^ 6 = w ^ 7 := by
          calc (w ^ 12) ^ 6 = (w ^ 13) ^ 5 * w ^ 7 := by ring
            _ = w ^ 7 := by rw [hw]; ring
        have h60 : (w ^ 12) ^ 5 = w ^ 8 := by
          calc (w ^ 12) ^ 5 = (w ^ 13) ^ 4 * w ^ 8 := by ring
            _ = w ^ 8 := by rw [hw]; ring
        have h24 : (w ^ 12) ^ 2 = w ^ 11 := by
          calc (w ^ 12) ^ 2 = (w ^ 13) * w ^ 11 := by ring
            _ = w ^ 11 := by rw [hw]; ring
        rw [hinv, h72, h60, h24]
        calc (w ^ 6 + w ^ 5 + w ^ 2 + 1) * (w ^ 7 + w ^ 8 + w ^ 11 + 1)
            = 3 + (1 + w + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6 +
                w ^ 7 + w ^ 8 + w ^ 9 + w ^ 10 + w ^ 11 + w ^ 12) +
              (w ^ 13 - 1) * (3 + w + w ^ 3 + w ^ 4) := by ring
          _ = 3 := by rw [hsum13, hw]; ring
      refine ⟨3, ?_⟩
      have hsq : ((‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 : ℝ) : ℂ) =
          (w ^ 6 + w ^ 5 + w ^ 2 + 1) * star (w ^ 6 + w ^ 5 + w ^ 2 + 1) := by
        change _ = (w ^ 6 + w ^ 5 + w ^ 2 + 1) * starRingEnd ℂ (w ^ 6 + w ^ 5 + w ^ 2 + 1)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj] at hsq
      exact_mod_cast hsq
