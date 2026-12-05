import OMAStatements.S_arxiv_2012_10759
import Mathlib

open OMA.S_arxiv_2012_10759

theorem OMA.aux_sin_pos (n j : ℕ) (hj : j ∈ Finset.Ico 1 n) :
    0 < Real.sin (halfAngle n j) := by
  rw [Finset.mem_Ico] at hj
  obtain ⟨h1, h2⟩ := hj
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjn : (j:ℝ) < n := by exact_mod_cast h2
  unfold halfAngle
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos
    positivity
  · rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left hjn Real.pi_pos

theorem OMA.aux_den (c v : ℝ) (hc : 0 < c) :
    HasDerivAt (fun a : ℝ => Real.sqrt (c ^ 2 + (a * v) ^ 2) ^ 3) 0 0 := by
  have h1 : HasDerivAt (fun a : ℝ => a * v) v 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const v
  have h2 : HasDerivAt (fun a : ℝ => c ^ 2 + (a * v) ^ 2) 0 0 := by
    have h := (h1.fun_pow 2).const_add (c ^ 2)
    refine h.congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun a : ℝ => Real.sqrt (c ^ 2 + (a * v) ^ 2)) 0 0 := by
    have hne : c ^ 2 + ((0:ℝ) * v) ^ 2 ≠ 0 := by
      have : 0 < c ^ 2 := by positivity
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      exact this.ne'
    have h := h2.sqrt hne
    refine h.congr_deriv ?_
    simp
  have h4 := h3.fun_pow 3
  refine h4.congr_deriv ?_
  simp

theorem OMA.aux_quot (c v : ℝ) (hc : 0 < c) (N : ℝ → ℝ) (N' : ℝ)
    (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun a : ℝ => N a / Real.sqrt (c ^ 2 + (a * v) ^ 2) ^ 3) (N' / c ^ 3) 0 := by
  have hD := OMA.aux_den c v hc
  have hD0 : Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3 = c ^ 3 := by
    simp [Real.sqrt_sq hc.le]
  have hc3 : c ^ 3 ≠ 0 := by positivity
  have hne : (fun a : ℝ => Real.sqrt (c ^ 2 + (a * v) ^ 2) ^ 3) 0 ≠ 0 := by
    show Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3 ≠ 0
    rw [hD0]; exact hc3
  have h := hN.fun_div hD hne
  refine h.congr_deriv ?_
  show (N' * Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3 - N 0 * 0) /
    (Real.sqrt (c ^ 2 + ((0:ℝ) * v) ^ 2) ^ 3) ^ 2 = N' / c ^ 3
  rw [hD0, mul_zero, sub_zero]
  field_simp

theorem OMA.aux_termwise (n k j : ℕ) (t : ℝ) (i : Fin 3) (hj : j ∈ Finset.Ico 1 n) :
    HasDerivAt (fun a : ℝ => numerator n k j t a i /
      Real.sqrt (chord n j ^ 2 + (a * verticalDifference n k j t) ^ 2) ^ 3)
      (if i = 2 then verticalDifference n k j t / chord n j ^ 3 else 0) 0 := by
  have hc : 0 < chord n j := by
    unfold chord
    have := OMA.aux_sin_pos n j hj
    positivity
  fin_cases i
  · have h := OMA.aux_quot (chord n j) (verticalDifference n k j t) hc
      (fun _ => 1 - Real.cos (2 * halfAngle n j)) 0 (hasDerivAt_const _ _)
    simpa [numerator] using h
  · have h := OMA.aux_quot (chord n j) (verticalDifference n k j t) hc
      (fun _ => -Real.sin (2 * halfAngle n j)) 0 (hasDerivAt_const _ _)
    simpa [numerator] using h
  · have h := OMA.aux_quot (chord n j) (verticalDifference n k j t) hc
      (fun a => a * verticalDifference n k j t) (verticalDifference n k j t)
      (by simpa using (hasDerivAt_id (0:ℝ)).mul_const (verticalDifference n k j t))
    simpa [numerator] using h

theorem OMA.aux_sum_deriv (n k : ℕ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun a => verticalForce n k t a i)
      (∑ j ∈ Finset.Ico 1 n,
        (if i = 2 then verticalDifference n k j t / chord n j ^ 3 else 0)) 0 := by
  unfold verticalForce
  exact HasDerivAt.fun_sum (fun j hj => OMA.aux_termwise n k j t i hj)

theorem OMA.aux_antisym (n k : ℕ) :
    ∑ j ∈ Finset.Ico 1 n,
      Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 = 0 := by
  have hrefl := Finset.sum_Ico_reflect
    (fun j => Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) 1
    (Nat.le_succ n)
  have e1 : n + 1 - n = 1 := by omega
  have e2 : n + 1 - 1 = n := by omega
  rw [e1, e2] at hrefl
  have hneg : ∀ j ∈ Finset.Ico 1 n,
      Real.sin (2 * k * halfAngle n (n - j)) / Real.sin (halfAngle n (n - j)) ^ 3 =
        -(Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hn : (n:ℝ) ≠ 0 := by
      have : 0 < n := by omega
      exact_mod_cast this.ne'
    have hh : halfAngle n (n - j) = Real.pi - halfAngle n j := by
      unfold halfAngle
      rw [Nat.cast_sub hj.2.le]
      field_simp
    have e : 2 * (k:ℝ) * (Real.pi - halfAngle n j) =
        k * (2 * Real.pi) - 2 * k * halfAngle n j := by ring
    rw [hh, Real.sin_pi_sub, e, Real.sin_nat_mul_two_pi_sub, neg_div]
  have hsum : ∑ j ∈ Finset.Ico 1 n,
      Real.sin (2 * k * halfAngle n (n - j)) / Real.sin (halfAngle n (n - j)) ^ 3 =
      -∑ j ∈ Finset.Ico 1 n,
        Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 := by
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  have hrefl' : ∑ j ∈ Finset.Ico 1 n,
      Real.sin (2 * k * halfAngle n (n - j)) / Real.sin (halfAngle n (n - j)) ^ 3 =
      ∑ j ∈ Finset.Ico 1 n,
        Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3 := hrefl
  linarith

theorem OMA.aux_star (n k : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
      sk n k * Real.sin t := by
  have hterm : ∀ j ∈ Finset.Ico 1 n, verticalDifference n k j t / chord n j ^ 3 =
      (1 / 4) * (Real.sin (k * halfAngle n j) ^ 2 / Real.sin (halfAngle n j) ^ 3) *
          Real.sin t -
        (Real.cos t / 8) *
          (Real.sin (2 * k * halfAngle n j) / Real.sin (halfAngle n j) ^ 3) := by
    intro j hj
    have hs := OMA.aux_sin_pos n j hj
    have hs' : Real.sin (halfAngle n j) ≠ 0 := hs.ne'
    unfold verticalDifference chord delay
    have hcos : Real.cos (2 * k * halfAngle n j) =
        1 - 2 * Real.sin (k * halfAngle n j) ^ 2 := by
      rw [mul_assoc, Real.cos_two_mul, Real.cos_sq']
      ring
    have e1 : Real.sin (t + 2 * k * halfAngle n j) =
        Real.sin t * (1 - 2 * Real.sin (k * halfAngle n j) ^ 2) +
          Real.cos t * Real.sin (2 * k * halfAngle n j) := by
      rw [Real.sin_add, hcos]
    rw [e1]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    OMA.aux_antisym, mul_zero, sub_zero, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_10759.main := by
  intro n k t i hn
  refine (OMA.aux_sum_deriv n k t i).congr_deriv ?_
  by_cases hi : i = 2
  · rw [if_pos hi]
    simp only [hi, if_true]
    exact OMA.aux_star n k t
  · rw [if_neg hi]
    simp [hi]
