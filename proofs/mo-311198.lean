import OMAStatements.S_mo_311198

open OMA.S_mo_311198

theorem OMA.solution : type_of% @OMA.S_mo_311198.main := by
  intro d k M ε hε
  unfold coveringNumber
  refine le_iInf₂ fun n hn => ?_
  obtain ⟨p, hp⟩ := hn
  apply ENNReal.div_le_of_le_mul
  set c := ENNReal.ofReal (2 * ε) with hc
  let U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i =>
    if h : i < n then Metric.closedBall (p ⟨i, h⟩) ε else ∅
  have hdiam : ∀ i, Metric.ediam (U i) ≤ c := by
    intro i
    by_cases h : i < n
    · simp only [U, dif_pos h]
      refine Metric.ediam_le fun x hx y hy => ?_
      rw [edist_dist, hc]
      apply ENNReal.ofReal_le_ofReal
      have h1 := Metric.mem_closedBall.1 hx
      have h2 := Metric.mem_closedBall.1 hy
      have := dist_triangle_right x y (p ⟨i, h⟩)
      linarith
    · simp [U, dif_neg h]
  have hcov : M ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hp hx)
    aesop
  calc content k c M ≤ ∑' i, (if U i = ∅ then 0 else Metric.ediam (U i) ^ k) := by
        unfold content
        exact iInf_le_of_le U (iInf_le_of_le hcov (iInf_le_of_le hdiam le_rfl))
    _ ≤ ∑' i : ℕ, (if i < n then c ^ k else 0) := by
        apply ENNReal.tsum_le_tsum
        intro i
        by_cases h : i < n
        · rw [if_pos h]
          split_ifs
          · exact bot_le
          · exact pow_le_pow_left' (hdiam i) k
        · aesop
    _ = n * c ^ k := by
        rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
          rw [Finset.mem_range] at hi
          simp [hi])]
        rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi))]
        simp
