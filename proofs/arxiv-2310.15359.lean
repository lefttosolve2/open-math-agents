import OMAStatements.S_arxiv_2310_15359

-- Problem: arxiv-2310.15359 (statement written in this run, statements/arxiv-2310.15359.lean)
-- Credit: @julianibarz

open OMA.S_arxiv_2310_15359

private theorem smoothAbs_hasDerivAt {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (smoothAbs ν) (smoothSlope ν x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ν ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).fun_pow 2).add_const (ν ^ 2)
  have hx : x ^ 2 + ν ^ 2 ≠ 0 := by positivity
  unfold smoothSlope smoothAbs
  rw [← mul_div_mul_left x (Real.sqrt (x ^ 2 + ν ^ 2)) (by norm_num : (2 : ℝ) ≠ 0)]
  exact h.sqrt hx

private theorem sample_hasDerivAt (a : ℝ) (p : Prop) [Decidable p] :
    HasDerivAt (fun t : ℝ ↦ a + if p then t else 0) (if p then 1 else 0) 0 := by
  by_cases hp : p
  · simpa only [if_pos hp, id_eq] using (hasDerivAt_id (0 : ℝ)).const_add a
  · simpa only [if_neg hp, add_zero] using hasDerivAt_const (x := (0 : ℝ)) (c := a)

private theorem difference_hasDerivAt {ν : ℝ} (hν : 0 < ν) (a b : ℝ)
    (p q : Prop) [Decidable p] [Decidable q] :
    HasDerivAt
      (fun t : ℝ ↦ smoothAbs ν ((a + if p then t else 0) - (b + if q then t else 0)))
      ((if p then smoothSlope ν (a - b) else 0) -
        (if q then smoothSlope ν (a - b) else 0)) 0 := by
  have h := (sample_hasDerivAt a p).sub (sample_hasDerivAt b q)
  have hs := (smoothAbs_hasDerivAt hν _).comp 0 h
  simpa only [Function.comp_def, Pi.sub_apply, ite_self, add_zero,
    mul_sub, mul_ite, mul_one, mul_zero] using hs

private theorem sum_road {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : R → ℕ → ℝ) :
    (∑ r, ∑ j ∈ Finset.range n, if r = r₀ ∧ p j then f r j else 0) =
      ∑ j ∈ Finset.range n, if p j then f r₀ j else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : p j <;> simp [hj]

private theorem sum_preceding (n k : ℕ) (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, if j + 1 = k then f j else 0) =
      if 0 < k then f (k - 1) else 0 := by
  by_cases h : 0 < k
  · have heq (j : ℕ) : (j + 1 = k) ↔ j = k - 1 := by omega
    have hm : k - 1 < n := by omega
    simp [heq, h, hm]
  · have heq (j : ℕ) : j + 1 ≠ k := by omega
    simp [heq, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  unfold totalVariation
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
    HasDerivAt.fun_sum (u := Finset.range n) fun j _ ↦
      difference_hasDerivAt hν (u r (j + 1)) (u r j)
        (r = r₀ ∧ j + 1 = k) (r = r₀ ∧ j = k)
  simp only [Finset.sum_sub_distrib, sum_road, sum_preceding n k hk,
    Finset.sum_ite_eq', Finset.mem_range] at h
  by_cases hpos : 0 < k
  · have hindex : k - 1 + 1 = k := by omega
    simpa only [if_pos hpos, hindex] using h
  · simpa only [if_neg hpos] using h
