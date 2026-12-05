import OMAStatements.S_arxiv_2310_15359
import Mathlib

open OMA.S_arxiv_2310_15359

theorem OMA.aux_smoothAbs_deriv (ν : ℝ) (hν : 0 < ν) (c m : ℝ) :
    HasDerivAt (fun t : ℝ => smoothAbs ν (c + m * t)) (m * smoothSlope ν c) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c + m * t) m 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul m).const_add c
  have h2 : HasDerivAt (fun t : ℝ => (c + m * t) ^ 2 + ν ^ 2) (2 * c * m) 0 := by
    have := (h1.pow 2).add_const (ν ^ 2)
    simpa using this
  have hpos : (0:ℝ) < c ^ 2 + ν ^ 2 := by positivity
  have hne : Real.sqrt (c ^ 2 + ν ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
  have h3 := h2.sqrt (by simpa using hpos.ne')
  unfold smoothAbs smoothSlope
  unfold smoothAbs
  convert h3 using 1
  simp only [mul_zero, add_zero]
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  have hfun : (fun t : ℝ => totalVariation n ν
        (fun r j ↦ u r j + if r = r₀ ∧ j = k then t else 0)) =
      fun t : ℝ => ∑ r, ∑ j ∈ Finset.range n,
        smoothAbs ν ((u r (j + 1) - u r j) +
          ((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) -
            (if r = r₀ ∧ j = k then (1:ℝ) else 0)) * t) := by
    funext t
    simp only [totalVariation]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    split_ifs <;> ring
  rw [hfun]
  have hD : HasDerivAt (fun t : ℝ => ∑ r, ∑ j ∈ Finset.range n,
        smoothAbs ν ((u r (j + 1) - u r j) +
          ((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) -
            (if r = r₀ ∧ j = k then (1:ℝ) else 0)) * t))
      (∑ r, ∑ j ∈ Finset.range n,
        ((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) -
          (if r = r₀ ∧ j = k then (1:ℝ) else 0)) * smoothSlope ν (u r (j + 1) - u r j)) 0 := by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun j _ => ?_
    exact OMA.aux_smoothAbs_deriv ν hν _ _
  refine hD.congr_deriv ?_
  rw [Finset.sum_eq_single r₀]
  · simp only [true_and, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    · rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hk' : k' < n := hk
        simp [Finset.sum_ite_eq', hk']
    · simp [Finset.sum_ite_eq']
  · intro r _ hr
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
