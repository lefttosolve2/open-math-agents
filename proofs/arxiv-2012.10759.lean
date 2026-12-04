import OMAStatements.S_arxiv_2012_10759
import Mathlib

namespace OMA.S_arxiv_2012_10759

open scoped BigOperators

theorem dj (s v : ℝ) (hs : 0 < s) (N : ℝ → ℝ) (N' : ℝ) (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun a => N a / Real.sqrt (s ^ 2 + (a * v) ^ 2) ^ 3) (N' / s ^ 3) 0 := by
  have h1 : HasDerivAt (fun a : ℝ => s ^ 2 + (a * v) ^ 2) 0 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const v).pow 2
    have := this.const_add (s ^ 2)
    simpa using this
  have h0 : s ^ 2 + ((0:ℝ) * v) ^ 2 ≠ 0 := by positivity
  have h2 := (h1.sqrt h0).fun_pow 3
  have hsq : Real.sqrt (s ^ 2 + ((0:ℝ) * v) ^ 2) = s := by
    simp [Real.sqrt_sq hs.le]
  have h3 := hN.div h2 (by beta_reduce; rw [hsq]; positivity)
  refine h3.congr_deriv ?_
  rw [hsq]
  field_simp
  ring

theorem refl0 (n k : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have key : ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 =
      ∑ j ∈ Finset.Ico 1 n, -(Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
    apply Finset.sum_nbij' (fun j => n - j) (fun j => n - j)
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp at hj ⊢; omega
    · intro j hj; simp at hj; omega
    · intro j hj; simp at hj; omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hc : ((n - j : ℕ) : ℝ) = n - j := by rw [Nat.cast_sub hj.2.le]
      have e1 : halfAngle n (n - j) = Real.pi - halfAngle n j := by
        simp only [halfAngle, hc]; field_simp
      have e2 : 2 * (k : ℝ) * (Real.pi - halfAngle n j) = (k : ℤ) * (2 * Real.pi) - 2 * k * halfAngle n j := by
        push_cast; ring
      rw [e1, e2, Real.sin_pi_sub, Real.sin_int_mul_two_pi_sub]
      ring
  rw [Finset.sum_neg_distrib] at key
  linarith

theorem mainP : ∀ (n k : ℕ) (t : ℝ) (i : Fin 3), 2 ≤ n →
    HasDerivAt (fun a => verticalForce n k t a i)
      (if i = 2 then sk n k * Real.sin t else 0) 0 := by
  intro n k t i hn
  have hs : ∀ j ∈ Finset.Ico 1 n, 0 < chord n j := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    unfold chord halfAngle
    have hnr : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : Real.sin (Real.pi * j / n) > 0 := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        positivity
      · rw [div_lt_iff₀ hnr]
        have : (j:ℝ) < n := by exact_mod_cast hj.2
        nlinarith [Real.pi_pos]
    linarith
  have hD : ∀ j ∈ Finset.Ico 1 n, HasDerivAt (fun a => numerator n k j t a i /
      Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      ((if i = 2 then verticalDifference n k j t else 0) / chord n j ^ 3) 0 := by
    intro j hj
    apply dj _ _ (hs j hj)
    fin_cases i
    · simpa [numerator] using hasDerivAt_const (0:ℝ) (1 - Real.cos (2 * halfAngle n j))
    · simpa [numerator] using hasDerivAt_const (0:ℝ) (-Real.sin (2 * halfAngle n j))
    · simpa [numerator] using (hasDerivAt_id (0:ℝ)).mul_const (verticalDifference n k j t)
  have := HasDerivAt.fun_sum hD
  unfold verticalForce
  refine this.congr_deriv ?_
  split_ifs with hi
  · have hterm : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
        Real.sin t * (1 / 4 * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3)) -
        Real.cos t / 8 * (Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
      intro j hj
      have hsn : Real.sin (halfAngle n j) ≠ 0 := by
        have := hs j hj; unfold chord at this; intro h; rw [h] at this; simp at this
      unfold verticalDifference chord delay
      rw [show 2 * (k:ℝ) * halfAngle n j = 2 * (k * halfAngle n j) by ring, Real.sin_add,
        Real.cos_two_mul, Real.sin_two_mul, Real.cos_sq']
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rw [show ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * (k:ℝ) * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 = 0
      from refl0 n k]
    unfold sk
    ring
  · simp

end OMA.S_arxiv_2012_10759

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main :=
  OMA.S_arxiv_2012_10759.mainP
