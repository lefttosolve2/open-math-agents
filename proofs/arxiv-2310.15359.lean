import OMAStatements.S_arxiv_2310_15359
import Mathlib

open OMA.S_arxiv_2310_15359

lemma term_deriv (ν : ℝ) (hν : 0 < ν) (a c : ℝ) :
    HasDerivAt (fun t : ℝ => smoothAbs ν (a + c * t)) (c * smoothSlope ν a) 0 := by
  have hpos : 0 < a ^ 2 + ν ^ 2 := by positivity
  have hl : HasDerivAt (fun t : ℝ => a + c * t) c 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul c).const_add a
  have h2 := ((hl.pow 2).add_const (ν ^ 2)).sqrt (by simpa using hpos.ne')
  unfold smoothSlope smoothAbs
  convert h2 using 1
  have hs : 0 < Real.sqrt (a ^ 2 + ν ^ 2) := Real.sqrt_pos.mpr hpos
  simp only [Pi.pow_apply]
  norm_num
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  set c : R → ℕ → ℝ := fun r j =>
    (if r = r₀ ∧ j + 1 = k then 1 else 0) - (if r = r₀ ∧ j = k then 1 else 0) with hc
  set a : R → ℕ → ℝ := fun r j => u r (j + 1) - u r j with ha
  have hfun : (fun t => totalVariation n ν
      (fun r j => u r j + if r = r₀ ∧ j = k then t else 0)) =
      (fun t => ∑ r, ∑ j ∈ Finset.range n, smoothAbs ν (a r j + c r j * t)) := by
    funext t
    unfold totalVariation
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => ?_))
    congr 1
    simp only [ha, hc]
    split_ifs <;> ring
  rw [hfun]
  have hd : HasDerivAt (fun t => ∑ r, ∑ j ∈ Finset.range n, smoothAbs ν (a r j + c r j * t))
      (∑ r, ∑ j ∈ Finset.range n, c r j * smoothSlope ν (a r j)) 0 := by
    exact HasDerivAt.fun_sum fun r _ =>
      HasDerivAt.fun_sum fun j _ => term_deriv ν hν (a r j) (c r j)
  convert hd using 1
  rw [Finset.sum_eq_single r₀]
  · simp only [hc, ha, true_and, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib]
    congr 1
    · cases k with
      | zero => simp
      | succ m =>
        have hm : m < n := by omega
        simp [Finset.sum_ite_eq', Finset.mem_range, hm, Nat.succ_eq_add_one]
    · rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
  · intro r _ hr
    simp [hc, hr]
  · intro h; exact absurd (Finset.mem_univ r₀) h
