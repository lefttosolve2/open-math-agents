import OMAStatements.S_mo_175866
import Mathlib

open Matrix OMA.S_mo_175866 in
theorem OMA.solution : type_of% @OMA.S_mo_175866.main := by
  intro d n P
  have hexp : ∀ (i j : Fin d) (t : ℝ), ∑ k, (P i k - t * P j k) ^ 2 =
      covariance P i i - 2 * t * covariance P i j + t ^ 2 * covariance P j j := by
    intro i j t
    simp only [covariance, dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨⟨fun ⟨l, hl⟩ => ?_, fun ⟨a, u, hau⟩ => ?_⟩, ?_⟩
  · by_cases hz : ∀ j, l j = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun i k => ?_⟩
      have h1 := hexp i i 0
      rw [hl, hz i] at h1
      simp only [zero_mul, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (P i k))).1 h1 k
        (Finset.mem_univ k)
      simp only [zero_mul]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      refine ⟨fun i => l i / l j, fun k => P j k, fun i k => ?_⟩
      have h1 := hexp i j (l i / l j)
      rw [hl, hl, hl] at h1
      have h0 : l i * l i - 2 * (l i / l j) * (l i * l j) + (l i / l j) ^ 2 * (l j * l j) = 0 := by
        field_simp; ring
      rw [h0] at h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => sq_nonneg (P i k - l i / l j * P j k))).1 h1 k (Finset.mem_univ k)
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      linarith
  · have hS : 0 ≤ ∑ k, u k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (u k))
    refine ⟨fun i => a i * Real.sqrt (∑ k, u k ^ 2), fun i j => ?_⟩
    have hs := Real.sq_sqrt hS
    have e : covariance P i j = a i * a j * ∑ k, u k ^ 2 := by
      simp only [covariance, dotProduct, hau, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [e]
    linear_combination (-(a i * a j)) * hs
  · intro j hj ⟨l, hl⟩ i k
    have hjj : 0 < l j * l j := by rw [← hl]; exact hj
    have hr : Real.sqrt (covariance P j j) ^ 2 = covariance P j j := Real.sq_sqrt hj.le
    have hr0 : Real.sqrt (covariance P j j) ≠ 0 := (Real.sqrt_pos.2 hj).ne'
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hr0 hr0),
      show Real.sqrt (covariance P j j) * Real.sqrt (covariance P j j) =
        Real.sqrt (covariance P j j) ^ 2 by ring, hr, hl i k, hl i j, hl k j, hl j j]
    ring
