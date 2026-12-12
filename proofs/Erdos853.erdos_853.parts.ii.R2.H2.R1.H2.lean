import OMAReductions.R_Erdos853_erdos_853_parts_ii_R2_H2_R1

/-!
# A positive zero count from Poisson binomial moments
Credit: @billylubanski

Truncate the alternating binomial identity after an odd index. Its
partial sum is nonpositive at every positive integer, but the limiting
average approaches exp(−μ) as the truncation increases. One sufficiently
large fixed odd index therefore suffices.
-/

open Filter Finset Topology

private lemma gap_truncation {J n : ℕ} (hJ : Odd J) (hn : n ≠ 0) :
    (∑ k ∈ range (J+1), (-1 : ℝ)^k * (n.choose k : ℝ)) ≤ 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : (∑ k ∈ range (J+1), (-1 : ℤ)^k * ((r+1).choose k : ℤ)) ≤ 0 := by
    rw [Int.alternating_sum_range_choose_eq_choose, hJ.neg_one_pow]
    simp
  exact_mod_cast h

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R2_H2_R1.H2 := by
  intro s f μ _ moments
  have hs : Tendsto (fun n => ∑ k ∈ range n, (-μ)^k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp (-μ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-μ)).tendsto_sum_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (lt_mem_nhds (Real.exp_pos _)))
  let J := 2*N+1
  have hJ : Odd J := ⟨N,rfl⟩
  have hpos := hN (J+1) (by dsimp [J]; omega)
  let A (k m : ℕ) := (-1 : ℝ)^k *
    ((∑ z ∈ s m, ((f z).choose k : ℝ)) / (s m).card)
  have hlim : Tendsto (fun m => ∑ k ∈ range (J+1), A k m) atTop
      (𝓝 (∑ k ∈ range (J+1), (-μ)^k / (k.factorial : ℝ))) := by
    apply tendsto_finsetSum
    intro k _
    have he : (-μ)^k / (k.factorial : ℝ) =
        (-1 : ℝ)^k * (μ^k / (k.factorial : ℝ)) := by rw [neg_pow, mul_div_assoc]
    rw [he]
    exact (moments k).const_mul _
  filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with m hm
  by_contra! bad
  apply hm.not_ge
  simp only [A, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [Finset.sum_comm]
  exact Finset.sum_nonpos fun z hz => gap_truncation hJ (bad z hz)
