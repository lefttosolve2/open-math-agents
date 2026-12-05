import OMAStatements.S_arxiv_2310_15359

open OMA.S_arxiv_2310_15359

namespace OMA.P_arxiv_2310_15359

lemma hasDeriv_smoothAbs (ν : ℝ) (hν : 0 < ν) (d c : ℝ) :
    HasDerivAt (fun t : ℝ => smoothAbs ν (d + c * t)) (c * smoothSlope ν d) 0 := by
  unfold smoothSlope smoothAbs
  have h := ((((hasDerivAt_id (0:ℝ)).const_mul c).const_add d).pow 2).add_const (ν ^ 2)
  have hne : (d + c * id (0:ℝ)) ^ 2 + ν ^ 2 ≠ 0 := by
    have : 0 < ν ^ 2 := by positivity
    have := sq_nonneg (d + c * id (0:ℝ))
    linarith
  have h2 := h.sqrt hne
  have hs : Real.sqrt (d ^ 2 + ν ^ 2) ≠ 0 := by
    have : 0 < d ^ 2 + ν ^ 2 := by positivity
    exact (Real.sqrt_pos.2 this).ne'
  convert h2 using 1
  simp only [id, Pi.pow_apply]
  norm_num
  field_simp

end OMA.P_arxiv_2310_15359

open OMA.P_arxiv_2310_15359 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  unfold totalVariation
  have hterm : ∀ r j, HasDerivAt
      (fun t : ℝ => smoothAbs ν ((u r (j + 1) + if r = r₀ ∧ j + 1 = k then t else 0) -
        (u r j + if r = r₀ ∧ j = k then t else 0)))
      (((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) - (if r = r₀ ∧ j = k then (1:ℝ) else 0)) *
        smoothSlope ν (u r (j + 1) - u r j)) 0 := by
    intro r j
    have h := hasDeriv_smoothAbs ν hν (u r (j + 1) - u r j)
      ((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) - (if r = r₀ ∧ j = k then (1:ℝ) else 0))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    congr 1
    split_ifs <;> ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun r _ => HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => hterm r j))
  have hval : ((if 0 < k then smoothSlope ν (u r₀ k - u r₀ (k - 1)) else 0) -
      (if k < n then smoothSlope ν (u r₀ (k + 1) - u r₀ k) else 0)) =
      ∑ r, ∑ j ∈ Finset.range n,
        ((if r = r₀ ∧ j + 1 = k then (1:ℝ) else 0) - (if r = r₀ ∧ j = k then (1:ℝ) else 0)) *
          smoothSlope ν (u r (j + 1) - u r j) := by
    symm
    rw [Finset.sum_eq_single r₀]
    · simp only [true_and, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_range]
      congr 1
      cases k with
      | zero => simp
      | succ m =>
        have hm : m < n := hk
        simp only [add_left_inj, Finset.sum_ite_eq', Finset.mem_range]
        rw [if_pos hm, if_pos (Nat.succ_pos m), Nat.add_sub_cancel]
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro j _
      simp [hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hval]
  exact hsum
