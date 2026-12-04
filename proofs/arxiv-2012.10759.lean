import OMAStatements.S_arxiv_2012_10759
import Mathlib

namespace OMA.X_arxiv_2012_10759

open OMA.S_arxiv_2012_10759

theorem term_deriv (c d : ℝ) (hc : 0 < c) (num : ℝ → ℝ) (N' : ℝ) (hnum : HasDerivAt num N' 0) :
    HasDerivAt (fun a => num a / Real.sqrt (c ^ 2 + (a * d) ^ 2) ^ 3) (N' / c ^ 3) 0 := by
  have hf : HasDerivAt (fun a : ℝ => c ^ 2 + (a * d) ^ 2) 0 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const d).fun_pow 2).const_add (c ^ 2)
    simpa using this
  have hne : (fun a : ℝ => c ^ 2 + (a * d) ^ 2) 0 ≠ 0 := by
    show c ^ 2 + (0 * d) ^ 2 ≠ 0
    positivity
  have hs := hf.sqrt hne
  have hg := hs.fun_pow 3
  have hval : Real.sqrt (c ^ 2 + (0 * d) ^ 2) = c := by
    simp [Real.sqrt_sq hc.le]
  have hg0 : (fun a : ℝ => Real.sqrt (c ^ 2 + (a * d) ^ 2) ^ 3) 0 ≠ 0 := by
    simp only [hval]; positivity
  have := hnum.div (by simpa using hg) hg0
  exact this.congr_deriv (by rw [hval, mul_zero, sub_zero]; field_simp)

theorem chord_pos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) : 0 < chord n j := by
  rw [Finset.mem_Ico] at hj
  unfold chord halfAngle
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have h2 : (j : ℝ) < n := by exact_mod_cast hj.2
  have : 0 < Real.sin (Real.pi * j / n) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  linarith

theorem term_id (t θ k : ℝ) (hs : Real.sin θ ≠ 0) :
    (Real.sin t - Real.sin (t + 2 * k * θ)) / (2 * Real.sin θ) ^ 3 =
      Real.sin t * (1 / 4 * (Real.sin (k * θ) ^ 2 / Real.sin θ ^ 3)) -
        Real.cos t * (Real.sin (2 * k * θ) / (8 * Real.sin θ ^ 3)) := by
  have h1 : Real.sin (t + 2 * k * θ) =
      Real.sin t * Real.cos (2 * k * θ) + Real.cos t * Real.sin (2 * k * θ) := Real.sin_add _ _
  have h2 : Real.cos (2 * k * θ) = 1 - 2 * Real.sin (k * θ) ^ 2 := by
    rw [show 2 * k * θ = 2 * (k * θ) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [h1, h2]
  field_simp
  ring

theorem anti_sum (n k : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3)
      = 0 := by
  set f : ℕ → ℝ := fun j =>
    Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3) with hfdef
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hrefl : ∀ j ∈ Finset.Ico 1 n, f (n - j) = - f j := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hθ : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle
      rw [Nat.cast_sub (by omega)]
      field_simp
    simp only [hfdef, hθ, Real.sin_pi_sub]
    have : 2 * (k : ℝ) * (Real.pi - halfAngle n j) =
        ((2 * k : ℕ) : ℝ) * Real.pi - 2 * k * halfAngle n j := by push_cast; ring
    have hc : Real.cos (((2 * k : ℕ) : ℝ) * Real.pi) = 1 := by
      rw [show ((2 * k : ℕ) : ℝ) * Real.pi = ((k : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.cos_nat_mul_two_pi k
    rw [this, Real.sin_sub, Real.sin_nat_mul_pi, hc]
    ring
  have hre : ∑ j ∈ Finset.Ico 1 n, f (n - j) = ∑ j ∈ Finset.Ico 1 n, f j := by
    apply Finset.sum_nbij' (fun j => n - j) (fun j => n - j)
    · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_Ico] at ha; omega
    · intro a ha; simp only [Finset.mem_Ico] at ha; omega
    · intro a ha; rfl
  have hneg : ∑ j ∈ Finset.Ico 1 n, f (n - j) = - ∑ j ∈ Finset.Ico 1 n, f j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hrefl
  show ∑ j ∈ Finset.Ico 1 n, f j = 0
  linarith

end OMA.X_arxiv_2012_10759

open OMA.S_arxiv_2012_10759 OMA.X_arxiv_2012_10759 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i hn
  unfold verticalForce
  have key : ∀ j ∈ Finset.Ico 1 n, HasDerivAt
      (fun a => numerator n k j t a i /
        Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      ((if i = 2 then verticalDifference n k j t else 0) / chord n j ^ 3) 0 := by
    intro j hj
    apply term_deriv _ _ (chord_pos n j hj)
    fin_cases i
    · simpa [numerator] using hasDerivAt_const (0 : ℝ) (1 - Real.cos (2 * halfAngle n j))
    · simpa [numerator] using hasDerivAt_const (0 : ℝ) (-Real.sin (2 * halfAngle n j))
    · simpa [numerator] using (hasDerivAt_id (0 : ℝ)).mul_const (verticalDifference n k j t)
  refine (HasDerivAt.fun_sum key).congr_deriv ?_
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · simp
  · simp
  · simp only [if_true]
    have hs : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
        Real.sin t * (1 / 4 * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3)) -
          Real.cos t * (Real.sin (2 * k * halfAngle n j) / (8 * Real.sin (halfAngle n j) ^ 3)) := by
      intro j hj
      have hc := chord_pos n j hj
      have hsin : Real.sin (halfAngle n j) ≠ 0 := by
        intro h0; unfold chord at hc; rw [h0] at hc; simp at hc
      unfold verticalDifference delay chord
      exact term_id t (halfAngle n j) k hsin
    rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [anti_sum n k hn]
    unfold sk
    ring
